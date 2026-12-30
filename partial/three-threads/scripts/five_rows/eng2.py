"""general exact prover: terms are arbitrary multisets of named nodes, each checked against the box of the base."""
from engine import Cell,sign,geq,pm,detG,divm
import time,itertools
POSBUD=[60];POSTIME=[6]
def negs(p):return sum(1 for x in p.coeffs() if x<0)
def subs_split(C,k,nm):
    """returns the two substitutions (lists of polynomials) of a split of N^k; '0',j: x_j=0 | x_j->x_j+1 ; '<',i,j: x_i>=x_j (x_i->x_i+x_j) | x_j>x_i (x_j->x_j+x_i+1)"""
    g=list(C.gens())
    if nm[0]=='0':
        A=list(g);A[nm[1]]=C.constant(0);B=list(g);B[nm[1]]=g[nm[1]]+1
    else:
        i,j=nm[1:];A=list(g);A[i]=g[i]+g[j];B=list(g);B[j]=g[j]+g[i]+1
    return A,B
from math import isqrt
CIRC=[0];LAST=[None]
def circuits(p):
    """certificate for p>=0 on nonnegative integers: every negative term -n*x^a is paid by
    (i) terms c*x^b with b>=a and equal support, as x^b>=x^a, or (ii) pairs c1*x^b, c2*x^(2a-b), as t*c1*x^b+t*c2*x^(2a-b) >= 2t*sqrt(c1*c2)*x^a.
    Exact integer arithmetic (weights t in 2^-40 units)."""
    M={tuple(int(e) for e in m):int(c) for m,c in zip(p.monoms(),p.coeffs())};neg=[(a,-c) for a,c in M.items() if c<0]
    if len(neg)>400:return False
    B=1<<40;pos={a:c*B for a,c in M.items() if c>0}
    for a,n in sorted(neg,key=lambda t:-t[1]):
        n*=B;L=[]
        for b,c in pos.items():
            if c<=0:continue
            if all(y>=x and (x>0)==(y>0) for x,y in zip(a,b)):L.append((c,b,None))
            else:
                d=tuple(2*x-y for x,y in zip(a,b))
                if b<d and min(d)>=0 and pos.get(d,0)>0:L.append((2*isqrt(c*pos[d]),b,d))
        L.sort(reverse=True,key=lambda t:t[0])
        for v,b,d in L:
            if d is None:
                u=min(n,pos[b]);pos[b]-=u;n-=u
            else:
                v=2*isqrt(pos[b]*pos[d])
                if v<=0:continue
                if v<=n:n-=v;pos[b]=0;pos[d]=0
                else:
                    t=n*B//v+1   # weight t/B
                    pos[b]-=pos[b]*t//B+1;pos[d]-=pos[d]*t//B+1
                    if pos[b]<0 or pos[d]<0:continue
                    n=0
            if n<=0:break
        if n>0:return False
    CIRC[0]+=1
    return True
def positive(p,cert=None):
    """p>=0 at all nonnegative integer points: recursion over splits until all coefficients are >=0. returns True/False; cert collects the split tree"""
    if circuits(p):return True
    C=p.context();k=len(C.gens());left=[POSBUD[0]];big=len(p.coeffs());T0=time.time()
    if big>4000:return False
    def rec(p,d,used):
        n=negs(p)
        if n==0:return True
        if d and n<40 and circuits(p):return True
        if p.is_constant():return False
        z=[0]*k
        if p(*z)<0:return False
        for v in ([5]*k,[1000]*k):
            if p(*v)<0:return False
        if d>12 or left[0]<=0 or time.time()-T0>POSTIME[0]:return False
        left[0]-=1;best=None;dg=p.degrees()
        act=[j for j in range(k) if dg[j]>0]
        for nm in [('<',i,j) for i,j in itertools.combinations(act,2)]+[('0',j) for j in act]:
            A,B=subs_split(C,k,nm);a=p.compose(*A);b=p.compose(*B);v=(negs(a)+negs(b),nm[0]=='0')
            if best is None or v<best[0]:best=(v,a,b,nm)
        if best[0][0]>=2*n and d>4:return False
        return rec(best[1],d+1,used) and rec(best[2],d+1,used)
    return rec(p,0,0)
def setup(c,forced):
    G=detG(c);one=c.one
    for f in forced:
        G=divm(c,G,c.l[f[0]]+f[1] if isinstance(f,tuple) else one*f)
        if G is None:return None
    while G[-1]==0:G.pop()
    return G
def node(c,x,par):
    """x: int const | ('L',i,off) -> l_i+off | 'p' | 'q' (par[x]=(i,j,k,E,c0): c0+k*l_j/(l_i-l_j+E); k=0 const, may be fraction c0=(a,b))"""
    l=c.l;one=c.one
    if isinstance(x,int):return one*x,one
    if isinstance(x,tuple):return l[x[1]]+x[2],one
    i,j,k,E,c0=par[x];cn,cd=c0 if isinstance(c0,tuple) else (c0,1)
    if k==0:return one*cn,one*cd
    e=l[i]-l[j]+E;return cn*e+cd*k*l[j],cd*e
def key(n):return (str(n[0]),str(n[1]))
def prove(forms,forced,F,cell=None):
    """F: par, base (list of nodes), terms (list of lists of nodes)"""
    c=cell or Cell(forms)
    if getattr(c,'G2',None) is None or c.f2!=tuple(forced):
        c.G2=setup(c,forced);c.f2=tuple(forced)
        if c.G2 is None:return False,('forced',)
    G=c.G2;n=len(G)-1;one=c.one;l=c.l;par=F['par'];nd={}
    def N(x):
        if x not in nd:nd[x]=node(c,x,par)
        return nd[x]
    if any(len(t)!=n for t in F['terms']+[F['base']]) or len(F['terms'])!=n+1:return False,('degree',n)
    memo={}
    def le(x,y,sh):
        k=(x,y,sh)
        if k not in memo:
            (a,b),(u,v)=N(x),N(y);w=(u+sh*v)*b-a*v;memo[k]=geq(w) or positive(w)
        return memo[k]
    def match(A,B,sh):
        A=list(A);B=list(B)
        if sh==0:
            for x in list(A):
                if x in B:A.remove(x);B.remove(x)
        if len(A)!=len(B):return False
        adj=[[j for j,y in enumerate(B) if le(x,y,sh)] for x in A];mt={}
        def aug(i,seen):
            for j in adj[i]:
                if j in seen:continue
                seen.add(j)
                if j not in mt or aug(mt[j],seen):mt[j]=i;return True
            return False
        return all(aug(i,set()) for i in range(len(A)))
    fn=[('L',)+f if isinstance(f,tuple) else f for f in forced]
    for t in F['terms']:
        if not match(F['base'],t,0):return False,('below',t)
        LHS=fn+list(t)+[1,2,3,4,5];RHS=fn+list(F['base'])
        for i in range(5):
            k=next((x for x in LHS if N(x)[1]==one and N(x)[0]==l[i]+1),None)
            if k is None:RHS.append(('L',i,0))
            else:LHS.remove(k)
        if not match(LHS,RHS,1):return False,('above',t)
    top=l[0];ch=True
    while ch:
        ch=False
        for f in fn:
            if N(f)[0]==top+1:top=top+1;ch=True;break
    allx=set(x for t in F['terms'] for x in t)|set(fn)|set(F['base'])
    for x in allx:
        a,b=N(x)
        if not geq((top+1)*b-a):return False,('max',x)
        if not geq(a-b):return False,('min',x)
    # coefficients
    R=list(G);den={};fac={};res=[];Tm=[[key(N(x)) for x in t] for t in F['terms']];val={key(v):v for v in nd.values()};alive=list(range(len(Tm)))
    def K(p):
        s=str(p);fac[s]=p;return s
    def prune(nums,d):
        for f in list(d):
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
        ch=None;roots=sorted(set(r for t in alive for r in Tm[t]))
        for r in roots:
            no=[t for t in alive if r not in Tm[t]]
            if len(no)==0: # common factor
                a0,b0=val[r];Rn=divm(c,R,a0,b0)
                if Rn is None:return False,('common',r)
                # R/den = (b0 m + a0) * Rn/den
                R=Rn
                for t in alive:Tm[t].remove(r)
                ch='c';break
        if ch=='c':continue
        for r in roots:
            no=[t for t in alive if r not in Tm[t]]
            if len(no)==1:ch=(r,no[0]);break
        if ch is None:
            # Cramer on the remaining small system
            k=len(alive);deg=len(R)-1
            if (k>6 and (c.k>2 or k>9)) or (k>5 and c.k>3) or deg!=k-1:return False,('system',k,deg)
            cols=[]
            for t in alive:
                f=[one]
                for x in Tm[t]:f=pm(f,list(val[x]),c.zero)
                f+= [c.zero]*(k-len(f));cols.append(f)
            def det(cs):
                m=len(cs)
                if m>5:   # Bareiss
                    A=[[cs[j][i] for j in range(m)] for i in range(m)];pv=one;sg=1
                    for a in range(m-1):
                        z=next((i for i in range(a,m) if A[i][a]!=0),None)
                        if z is None:return c.zero
                        if z!=a:A[a],A[z]=A[z],A[a];sg=-sg
                        for i in range(a+1,m):
                            for j in range(a+1,m):A[i][j]=divmod(A[i][j]*A[a][a]-A[i][a]*A[a][j],pv)[0]
                        pv=A[a][a]
                    return A[-1][-1]*sg
                def d(row,cc):
                    if row==m:return one
                    s=c.zero
                    for a,j in enumerate(cc):
                        if cs[j][row]!=0:s+=(-1)**a*cs[j][row]*d(row+1,cc[:a]+cc[a+1:])
                    return s
                return d(0,tuple(range(m)))
            D=det(cols);
            sd=sign(D)
            if sd not in(1,-1):
                # allow cancellation of a common factor by gcd
                g=D
                Ns=[det(cols[:j]+[R]+cols[j+1:]) for j in range(k)]
                for u in Ns:g=g.gcd(u)
                D,_=divmod(D,g);Ns=[divmod(u,g)[0] for u in Ns];sd=sign(D)
                if sd not in(1,-1):
                    if positive(D-1):sd=1
                    elif positive(-D-1):sd=-1
                    else:return False,('det sign',)
            else:Ns=[det(cols[:j]+[R]+cols[j+1:]) for j in range(k)]
            for t,u in zip(alive,Ns):
                if sd<0:u=-u
                q,_=prune([u],dict(den));bad=[x for x in q[0].coeffs() if x<0]
                if bad and not positive(q[0]):
                    LAST[0]=q[0];return False,('sign',str(F['terms'][t]),len(bad),len(q[0].coeffs()))
                res.append(len(q[0].coeffs()))
            break
        r,t=ch;a0,b0=val[r];deg=len(R)-1;v=c.zero;bp=one
        for k in range(deg,-1,-1):v=v*(-a0)+R[k]*bp;bp=bp*b0
        sg=1;d2=dict(den);add=[]
        for x in Tm[t]:
            a,b=val[x];w=a*b0-b*a0;s=sign(w)
            if s not in (1,-1) and w!=0:
                if positive(w-1):s=1
                elif positive(-w-1):s=-1
            if s==1:pass
            elif s==-1:w=-w;sg=-sg
            else:return False,('denominator sign',x,r)
            add.append(w)
        extra=deg-len(Tm[t])
        if extra<0:return False,('extra',)
        if b0!=1:add+=[b0]*extra
        for w in add:k=K(w);d2[k]=d2.get(k,0)+1
        num=v*sg;q,_=prune([num],dict(d2));q=q[0];bad=[x for x in q.coeffs() if x<0]
        if bad and not positive(q):
            LAST[0]=q;return False,('sign',str(F['terms'][t]),len(bad),len(q.coeffs()))
        res.append(len(q.coeffs()))
        if len(alive)>1:
            V=one
            for w in add:V*=w
            fp=[one]
            for x in Tm[t]:fp=pm(fp,list(val[x]),c.zero)
            k=max(len(R),len(fp));Nn=[(R[i] if i<len(R) else c.zero)*V-(fp[i] if i<len(fp) else c.zero)*num for i in range(k)]
            while len(Nn)>1 and Nn[-1]==0:Nn.pop()
            if len(Nn)==1:
                if Nn[0]==0:break   # identity already complete, remaining coefficients are 0
                return False,('division',)
            Nn=divm(c,Nn,a0,b0)
            if Nn is None:return False,('division',)
            R,den=prune(Nn,d2)
        alive.remove(t)
        for t2 in alive:Tm[t2].remove(r)
    return True,{'terms':res}
