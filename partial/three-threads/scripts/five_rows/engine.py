"""Exact prover for one cell of five-row shapes.
cell: list of 5 linear forms (c0,c1,...,ck): l_i = c0 + sum c_j x_j, x_j >= 0.   formula: dict(a,par,lows,opt,chain)
prove(cell, forced, formula) -> (True, info) or (False, reason). All arithmetic exact (FLINT integer polynomials)."""
import itertools,time
from flint import fmpz_mpoly_ctx,Ordering
class Cell:
    def __init__(s,forms):
        s.k=max(1,len(forms[0])-1);s.C=fmpz_mpoly_ctx.get(tuple('x%d'%i for i in range(s.k)),Ordering.lex);g=s.C.gens();s.one=s.C.constant(1);s.zero=s.C.constant(0)
        s.l=[s.C.constant(int(f[0]))+sum((int(c)*g[i] for i,c in enumerate(f[1:]) if c),s.zero) for f in forms];s.G=None
def sign(p):  # manifest sign on x>=0: +1 (>0), 0 (>=0), -1 (<0), -0.5 (<=0), None unknown ; '0' for zero
    if p==0:return '0'
    cs=p.coeffs();pos=all(c>0 for c in cs);neg=all(c<0 for c in cs)
    if not(pos or neg):return None
    const=any(all(int(e)==0 for e in m) for m in p.monoms())
    return (1 if const else 0.5) if pos else (-1 if const else -0.5)
def geq(p): return sign(p) in ('0',1,0.5)
def pm(f,g,z):
    o=[z]*(len(f)+len(g)-1)
    for i,a in enumerate(f):
        if a==0:continue
        for j,b in enumerate(g):o[i+j]+=a*b
    return o
def detG(c,R=5):
    one,zero,l=c.one,c.zero,c.l
    def ent(i,j):
        p=[one]
        for t in range(1,j+1):p=pm(p,[one*(i+1-t),one],zero)
        k=one
        for q in range(j+2,R+1):k*=l[i]-(i+1)+q
        return [k*v for v in p]
    E=[[ent(i,j) for j in range(R)] for i in range(R)]
    from functools import lru_cache
    @lru_cache(None)
    def d(i,cols):
        if i==R:return (one,)
        r=[]
        for n,j in enumerate(cols):
            t=pm(E[i][j],d(i+1,cols[:n]+cols[n+1:]),zero);k=max(len(r),len(t));r=[(r[x] if x<len(r) else zero)+(-1)**n*(t[x] if x<len(t) else zero) for x in range(k)]
        return tuple(r)
    g=list(d(0,tuple(range(R))))
    while g and g[-1]==0:g.pop()
    return g
def divm(c,R,a,b=None):
    o=[None]*(len(R)-1);z=c.zero
    for t in range(len(R)-1,0,-1):
        x=R[t]-(a*o[t] if t<len(o) else z)
        if b is None or b==1:o[t-1]=x
        else:
            q,r=divmod(x,b);assert r==0,'div';o[t-1]=q
    if R[0]-a*o[0]!=0:return None
    return o
def params(c,par):
    l=c.l
    if par is None:return {}
    if len(par)==2:
        o={}
        for nm,(i,j,k,E,c1) in zip('pq',par):
            if k==0:o[nm]=(c1*c.one,c.one)
            else:
                e=l[i]-l[j]+E;o[nm]=(c1*e+k*l[j],e)
        return o
    if len(par)==6:
        k1,E,k2,E2,c1,c2=par;e1=l[0]-l[4]+E;e2=l[0]-l[3]+E2;return {'p':(c1*e1+k1*l[4],e1),'q':(c2*e2+k2*l[3],e2)}
    k1,k2,E,c1,c2=par;e=l[0]-l[4]+E;return {'p':(c1*e+k1*l[4],e),'q':(c2*e+k2*l[4],e)}
def prove(forms,forced,F,verbose=False,cell=None):
    """forced: list of (i,off): factor m+l_i+off, or ints. F: a,par,lows,highs [(i,off)..] top first, chain of strings ixyh"""
    T0=time.time();c=cell or Cell(forms);one=c.one;l=c.l
    if c.G is None:
        G=detG(c)
        for f in forced:
            a=l[f[0]]+f[1] if isinstance(f,tuple) else one*f
            G=divm(c,G,a)
            if G is None:return False,'forced factor %s fails'%(f,)
        while G[-1]==0:G.pop()
        c.G=G
    G=c.G;n=len(G)-1
    if n!=len(F['chain'])-1:return False,'degree %d'%n
    roots={str(i):(one*i,one) for i in range(1,7)};roots.update(params(c,F['par']))
    H=[]
    for h,(i,o) in enumerate(F['highs']):roots['H%d'%h]=(l[i]+o,one);H.append('H%d'%h)
    terms=[]
    for s in F['chain']:
        i,x,y,h=map(int,s);terms.append([str(v) for v in F['lows'][:i]]+['p']*x+['q']*y+H[:h])
    # ---- box condition
    def le(x,y,sh=0): # root x <= root y + sh
        if x==y:return sh>=0
        (a,b),(u,v)=roots[x],roots[y];return geq((u+sh*v)*b-a*v)
    def match(A,B,sh=0): # sorted domination A<=B+sh via perfect matching
        A=list(A);B=list(B)
        for x in list(A):
            if sh==0 and x in B:A.remove(x);B.remove(x)
        if len(A)!=len(B):return False
        adj=[[j for j,y in enumerate(B) if le(x,y,sh)] for x in A];mt={}
        def aug(i,seen):
            for j in adj[i]:
                if j in seen:continue
                seen.add(j)
                if j not in mt or aug(mt[j],seen):mt[j]=i;return True
            return False
        return all(aug(i,set()) for i in range(len(A)))
    for s,t in zip(terms,terms[1:]):
        if not match(s,t):return False,('raise',s,t)
    # end <= start+1 :  forced + end - {L1..L5} + {1..5} <= (forced+1) + (start+1)
    ext={}
    def nm(kind):
        if isinstance(kind,int):
            roots[str(kind)]=(one*kind,one);return str(kind)
        i,o=kind;k='l%d+%d'%(i,o);roots[k]=(l[i]+o,one);return k
    LHS=[nm(f) for f in forced]+terms[-1]+[str(i) for i in range(1,6)];RHS=[nm(f) for f in forced]+terms[0]
    for i in range(5):
        v=l[i]+1;k=next((x for x in LHS if roots[x][1]==1 and roots[x][0]==v),None)
        if k is None:
            RHS.append(None);roots['L%d'%i]=(v-1,one);RHS[-1]='L%d'%i   # keep it on the other side (shifted by 1 there)
        else:LHS.remove(k)
    if not match(LHS,RHS,1):return False,('end',LHS,RHS)
    # containment: [1..l1] in M (l1>=1) plus forced; maximal element <= top+1
    top=l[0];ch=True
    while ch:
        ch=False
        for f in forced:
            v=l[f[0]]+f[1] if isinstance(f,tuple) else one*f
            if v==top+1:top=top+1;ch=True;break
    for x in H+[nm(f) for f in forced]:
        if not geq(top+1-roots[x][0]):return False,('max',x)
    for x in ('p','q'):
        if x in roots and any(x in t for t in terms) and not geq(roots[x][0]-roots[x][1]):return False,('min',x)
    # ---- coefficients
    R=list(G);den={};fac={};res=[];Tm=[list(t) for t in terms];alive=list(range(len(Tm)));small=[]
    def key(p):
        s=str(p);fac[s]=p;return s
    def prune(nums,d):
        for f in list(d):
            if len(fac[f].coeffs())==1 and fac[f].is_constant():
                pass
            while d[f]>0:
                q=[]
                for u in nums:
                    a,r=divmod(u,fac[f])
                    if r!=0:q=None;break
                    q.append(a)
                if q is None:break
                nums=q;d[f]-=1
        return nums,{k:e for k,e in d.items() if e}
    while alive:
        # find a root contained in all alive terms but one
        ch=None
        for r in ['H%d'%i for i in range(5)]+['1','2','3','4','q','p']:
            if r not in roots:continue
            no=[t for t in alive if not any(roots[x]==roots[r] for x in Tm[t])]
            if len(no)==1 and (len(alive)==1 or True):
                a0,b0=roots[r]
                ch=(r,no[0]);break
        if len(alive)==1 and ch is None: # single term: R/f constant: use leading coefficient
            t=alive[0];lead=one
            for x in Tm[t]:lead*=roots[x][1]
            if len(R)-1!=len(Tm[t]):return False,'deg end'
            num=R[-1];d2=dict(den);k=key(lead);d2[k]=d2.get(k,0)+1;q,_=prune([num],d2);res.append((t,q[0]));alive=[];break
        if ch is None:return False,('peel',[Tm[t] for t in alive])
        r,t=ch;a0,b0=roots[r];deg=len(R)-1;v=c.zero;bp=one
        for k in range(deg,-1,-1):
            v=v*(-a0)+R[k]*bp;bp=bp*b0
        sg=1;d2=dict(den);f=Tm[t];add=[]
        for x in f:
            a,b=roots[x];w=a*b0-b*a0;s=sign(w)
            if s in (1,0.5):pass
            elif s in (-1,-0.5):w=-w;sg=-sg
            else:return False,('denominator sign',x,r)
            if s in (0.5,-0.5):small.append((x,r))
            add.append(w)
        extra=deg-len(f)
        if extra<0:return False,'extra'
        if b0!=1:add+= [b0]*extra
        for w in add:
            k=key(w);d2[k]=d2.get(k,0)+1
        num=v*sg;q,dq=prune([num],dict(d2));q=q[0]
        bad=[x for x in q.coeffs() if x<0]
        if verbose:print('  term',F['chain'][t],'at',r,'terms',len(q.coeffs()) if q!=0 else 0,'neg',len(bad),round(time.time()-T0,1),flush=True)
        if bad:return False,('sign',F['chain'][t],len(bad),len(q.coeffs()))
        res.append((t,q))
        if len(alive)>1:
            V=one
            for w in add:V*=w
            fp=[one]
            for x in f:fp=pm(fp,[roots[x][0],roots[x][1]],c.zero)
            k=max(len(R),len(fp));N=[(R[i] if i<len(R) else c.zero)*V-(fp[i] if i<len(fp) else c.zero)*num for i in range(k)]
            while len(N)>1 and N[-1]==0:N.pop()
            N=divm(c,N,a0,b0)
            if N is None:return False,'division'
            R,den=prune(N,d2)
        alive.remove(t)
        for t2 in alive:
            x=next(x for x in Tm[t2] if roots[x]==roots[r]);Tm[t2].remove(x)
    for t,q in res:
        if any(x<0 for x in q.coeffs()):return False,('sign',F['chain'][t])
    if small:return False,('degenerate denominators',small)
    return True,{'terms':[len(q.coeffs()) for _,q in res],'time':round(time.time()-T0,1)}
