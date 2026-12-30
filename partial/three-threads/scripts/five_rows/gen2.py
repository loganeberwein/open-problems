"""LP-based formula search + recursive exact prover, for arbitrary cells. formula F=dict(par,base,terms)"""
import sys,os,random,itertools,time,pickle,numpy as np
from cells5 import Kind,sM,points,splits,dv,blocks,Q,Gnum
import eng2,swap
from engine import Cell
from functools import lru_cache
from scipy.optimize import linprog,nnls
def val(x,l,par):
    if isinstance(x,int):return float(x)
    if isinstance(x,tuple):return float(l[x[1]]+x[2])
    i,j,k,E,c=par[x];c=c[0]/c[1] if isinstance(c,tuple) else c
    return c+(k*l[j]/(l[i]-l[j]+E) if k else 0.)
class Ctx:
    """shapes in a cell, with symbolic forced factors (list of const or (i,off))"""
    def __init__(s,forced,n):s.forced=tuple(forced);s.n=n;s.c={}
    def res(s,l):
        if l not in s.c:
            g=[Q(v) for v in Gnum(l)]
            for f in s.forced:
                g=dv(g,l[f[0]]+f[1] if isinstance(f,tuple) else f)
            s.c[l]=np.array([float(v/Q(l[0])**(len(g)-1-k)) for k,v in enumerate(g)])
        return s.c[l]
def gval(X,l):
    k=('v',l)
    if k not in X.c:
        g=X.res(l);s=l[0];n=X.n;pt=np.geomspace(.7,s*1.5,n+1);X.c[k]=(pt,np.log(sum(g[k]*(pt/s)**k for k in range(n+1)))+n*np.log(s))
    return X.c[k]
def coefs(X,l,F):
    pt,gv=gval(X,l);V={x:np.log(val(x,l,F['par'])+pt) for t in F['terms'] for x in t}
    A=np.exp(np.array([sum((V[x] for x in t),0*pt) for t in F['terms']])-gv).T;A/=A.max(0)
    try:return np.linalg.solve(A,np.ones(X.n+1))
    except np.linalg.LinAlgError:return np.full(X.n+1,-1.)
from flint import fmpq_mat,fmpq
def vq(x,l,par):
    if isinstance(x,int):return Q(x)
    if isinstance(x,tuple):return Q(l[x[1]]+x[2])
    i,j,k,E,c=par[x];c=Q(*c) if isinstance(c,tuple) else Q(c)
    return c+(Q(k*l[j],l[i]-l[j]+E) if k else 0)
def goodx(X,l,F):
    """exact sign test of the coefficients at a (possibly huge) shape"""
    n=X.n;k=('x',l)
    if k not in X.c:
        g=[Q(v) for v in Gnum(l)]
        for f in X.forced:g=dv(g,l[f[0]]+f[1] if isinstance(f,tuple) else f)
        ms=[1,2,3,4,6,9,14,22,35,60,99][:n+1];X.c[k]=(ms,[sum(v*m**i for i,v in enumerate(g)) for m in ms])
    ms,y=X.c[k];V={x:vq(x,l,F['par']) for t in F['terms'] for x in t};A=[]
    for m in ms:
        for t in F['terms']:
            v=Q(1)
            for x in t:v*=m+V[x]
            A.append(fmpq(v.numerator,v.denominator))
    try:z=fmpq_mat(n+1,n+1,A).solve(fmpq_mat(n+1,1,[fmpq(v.numerator,v.denominator) for v in y]))
    except ZeroDivisionError:return False
    return all(z[i,0]>=0 for i in range(n+1))
def farpts(L):
    k=len(L[0])-1;rs=random.Random(7);S=[]
    if k==0:return []
    if k==1:V=[(10**4,),(10**7,)]
    elif k==2:V=list(itertools.product((0,40,3000,10**7),(0,40,3000,10**7)))[1:]
    else:V=[(1,)*k,(10**6,)*k]+[tuple(rs.choice((0,0,2,40,1000,3000)) for _ in range(k)) for _ in range(20)]+[tuple(rs.choice((0,2,40,1000,10**4,10**6)) for _ in range(k)) for _ in range(12)]
    return [tuple(t[0]+sum(c*x for c,x in zip(t[1:],v)) for t in L) for v in V]
def witness(p):
    """a point with p<0, looked for along directions where a negative monomial dominates"""
    M=[(tuple(int(e) for e in m),int(c)) for m,c in zip(p.monoms(),p.coeffs())];neg=[a for a,c in M if c<0];P=np.array([a for a,c in M if c>0],float);k=P.shape[1];out=[]
    for a in neg[:6]:
        r=linprog([0]*k+[-1],A_ub=np.hstack([P-np.array(a,float),np.ones((len(P),1))]),b_ub=np.zeros(len(P)),bounds=[(0,1)]*k+[(None,1)],method='highs')
        if r.status!=0 or r.x[-1]<1e-6:continue
        for e in (1,1.5,2,2.5,3,3.5,4,5,6,8,10,14):
            x=[int(round(10**(e*w))) if w>1e-9 else 0 for w in r.x[:k]]
            if p(*x)<0:out.append(tuple(x));break
        if out:break
    return out
def coords(L,l):
    A=np.array([t[1:] for t in L],float);b=np.array([y-t[0] for y,t in zip(l,L)],float);x=np.rint(np.linalg.lstsq(A,b,rcond=None)[0]);x=[int(v) for v in x]
    return min(x,default=0)>=0 and all(t[0]+sum(c*v for c,v in zip(t[1:],x))==y for t,y in zip(L,l))
def frate(X,far,F):
    b=0
    for i,l in enumerate(far):
        if not goodx(X,l,F):b+=1
        if b and i>=11:break
    return 1-b/(len(far)+1e-9)
def goodl(X,l,F):
    LD=np.longdouble;k=('l',l);n=X.n;s=l[0]
    if k not in X.c:
        g=X.res(l);pt=np.geomspace(.7,s*1.5,n+1).astype(LD);X.c[k]=(pt,np.log(sum(LD(g[k])*(pt/s)**k for k in range(n+1)))+n*np.log(LD(s)))
    pt,gv=X.c[k];V={x:np.log(LD(val(x,l,F['par']))+pt) for t in F['terms'] for x in t}
    A=np.exp(np.array([sum(V[x] for x in t) for t in F['terms']])-gv).T;A/=A.max(0);z=swap.solve(A,np.ones((n+1,1),LD))
    return z is not None and z.min()>=-1e-13
def good(X,l,F):
    m=coefs(X,l,F).min()
    return m>=-1e-12 or (m>-.05 and (goodx(X,l,F) if l[0]>300 else goodl(X,l,F)))
@lru_cache(12)
def counts(k,n):
    out=[]
    def rec(i,left,cur):
        if i==k-1:out.append(cur+[left]);return
        for a in range(left+1):rec(i+1,left-a,cur+[a])
    rec(0,n,[]);return np.array(out,dtype=np.int16)
def valid(X,l,par,base,nodes,Cn):
    v=np.array([val(x,l,par) for x in nodes]);b=np.array([val(x,l,par) for x in base]);F=np.array([l[f[0]]+f[1] if isinstance(f,tuple) else f for f in X.forced] or [1e9],float);T=set()
    for z in list(v)+list(b)+[x+1 for x in l]+list(F[F<1e8])+list(range(1,8)):
        for s in (0,1):T|={z+s,z+s-1e-6}
    T=np.array(sorted(t for t in T if t>=0));M=lambda t:sM(l,t)*(t>0)+(F[None]<=t[:,None]+1e-9).sum(1);MT=M(T)
    U=(b[None]<=T[:,None]+1e-9).sum(1);W=np.where(T>=1-1e-9,M(np.maximum(T-1,0)),0)+(b[None]<=T[:,None]-1+1e-9).sum(1)-MT
    e=Cn@(v[:,None]<=T[None]+1e-9).astype(np.int16)
    pre=set(range(1,l[0]+1))|set(F[F<1e8].astype(int));c=0
    while c+1 in pre:c+=1
    ok=((e<=U)&(e>=W)).all(1);big=v>c+1+1e-9
    if big.any():ok&=(Cn[:,big]==0).all(1)
    return ok
def search(X,sh,configs,nsup=5,want=.99,seed=0,tlimit=60,far=(),more=()):
    rd=np.random.default_rng(seed);out=[];T0=time.time();n=X.n
    for par,base,nodes in configs:
        if time.time()-T0>tlimit:break
        if any(val(x,l,par)<1-1e-9 for l in sh[:3] for x in par):continue
        D=counts(len(nodes),n)
        if len(D)>24000:D=D[rd.choice(len(D),24000,replace=False)]
        for l in list(sh)+[mf_ for mf_ in far if mf_[0]<2*10**4][:3]:
            D=D[valid(X,l,par,base,nodes,D)]
            if len(D)<n+1:break
        if len(D)<n+1:continue
        DF=D
        if len(D)>3000:D=D[rd.choice(len(D),3000,replace=False)]
        LP=[]
        mf=[l for l in far if l[0]<2*10**4]
        for l in [sh[i] for i in rd.permutation(len(sh))[:5]]+[mf[i] for i in rd.permutation(len(mf))[:4]]:
            v=np.array([val(x,l,par) for x in nodes]);pt=np.geomspace(.7,l[0]*1.5,n+1);LG=D@np.log(v[:,None]+pt[None]);g=X.res(l);s=l[0];gv=np.log(sum(g[k]*(pt/s)**k for k in range(n+1)))+n*np.log(s)
            A=np.exp(LG-gv[None]).T;A/=A.max(0);q,rr=np.linalg.qr(A.T);h=np.linalg.solve(rr.T,np.ones(n+1));LP.append((q.T*30,h*30))
        dead=False;miss=0;As=None
        for z in range(min(nsup,3)):
            keep=[]
            for y in rd.permutation(len(LP))[:4]:
                A,hh=LP[y];w=np.exp(rd.normal(size=A.shape[1])*1.2)
                try:xx,rr=nnls(A*w,hh,maxiter=200)
                except RuntimeError:continue
                if rr>1e-7*np.linalg.norm(hh):
                    miss+=1
                    if miss>6:dead=True;break
                    continue
                S=list(np.flatnonzero(xx))[:n+1]
                while len(S)<n+1:
                    j=int(rd.integers(len(D)))
                    if j not in S:S.append(j)
                keep=[np.array(S)];break
            for S in keep[-1:]:
                def add(S):
                    F=dict(par=par,base=list(base),terms=[[x for x,k in zip(nodes,D[i]) for _ in range(k)] for i in S]);F['terms'].sort(key=str)
                    if any(F==G for _,G in out):return 0
                    sc=sum(good(X,q,F) for q in sh)/len(sh)
                    if sc==1 and far:sc=(1+frate(X,far,F))/2
                    out.append((sc,F));return sc
                sc=add(S)
                if sc<1 and len(D)<=9000 and more:
                    T=list(dict.fromkeys([sh[i] for i in rd.permutation(len(sh))[:4]]+[more[i] for i in rd.permutation(len(more))[:4]]+[mf[i] for i in rd.permutation(len(mf))[:4]]));As=swap.mats(X,T,par,nodes,D,val);dead=True;rs_=0
                    for rnd in range(20):
                        w=swap.improve(As,S,22 if rnd else 12,rd)
                        if w is not None and w[0]<len(As) and len(DF)>len(D) and w[0]>=.75*len(As) and rs_<6:
                            rs_+=1;D=np.vstack([D[np.array(w[1])],DF[rd.choice(len(DF),2500,replace=False)]]);D=np.array(list(dict.fromkeys(map(tuple,D))),dtype=DF.dtype);S=list(range(n+1));As=swap.mats(X,T,par,nodes,D,val);continue
                        if w is None or w[0]<len(As):break
                        S=w[1];F=dict(par=par,base=list(base),terms=[[x for x,k in zip(nodes,D[i]) for _ in range(k)] for i in S])
                        bad=[l for l in dict.fromkeys(more+mf) if l not in T and not good(X,l,F)]
                        if not bad:
                            bad=[l for l in far if l not in T and l[0]<10**8 and not goodx(X,l,F)][:4] if rnd<10 else []
                            if not bad:sc=max(sc,add(S));dead=False;break
                        nw=[bad[i] for i in rd.permutation(len(bad))[:4]];T+=nw;As+=swap.mats(X,nw,par,nodes,D,val)
                    else:sc=max(sc,add(S))
                    if dead and w:add(w[1])
                    if rs_:dead=True
                if sc>=want and sum(1 for s_,_ in out if s_>=want)>=2:return sorted(out,key=lambda t:-t[0])
            if dead:break
    return sorted(out,key=lambda t:-t[0])
def configs(K,n,R,ext,extra_high=(),small=False):
    """R long rows"""
    low=[1]+list(range(1,R));m=n-len(low);bl=blocks(K.p);H=[];i=0
    for b in bl:
        H+=[('L',i,1+s) for s in range(b)];i+=b
    H+=list(extra_high);cons=list(range(1,(6 if small else 5 if K.tail and R<=3 else R)+1));out=[]
    j=R-1;Qs=[(0,j,6,8,3),(0,j,4,6,3),(0,j,4,8,2),(0,j,8,8,3),(0,j,2,4,2)]
    if ext:Qs+=[(0,j,3,4,3),(0,j,2,4,3),(0,j,1,4,1),(0,j,4,4,2)]+[(i,k)+z for k in range(1,R) for i in range(k) if (i,k)!=(0,j) for z in ((6,8,3),(3,4,3),(2,4,2))]
    if m<0:
        for lows in itertools.combinations(low,n):out.append(({},list(lows),cons+H))
        return out
    for q in Qs:
        for c in range(0,m+1):
            for con in itertools.combinations_with_replacement((1,2,3,4) if small or (K.tail and R<=2) else (1,2,3),c):
                if con and con[-1]==3 and not ext:continue
                b=sorted(low+list(con));mids=['q']*(m-c)
                if c==m and q!=Qs[0]:continue
                out.append(({'q':q} if m-c else {},b+mids,cons+(['q'] if m-c else [])+H))
    random.Random(1).shuffle(out);return out
def cfg2(K,n,R): # two interior points
    low=[1]+list(range(1,R));m=n-len(low);out=[];H=[];i=0
    for b in blocks(K.p):H+=[('L',i,1+s) for s in range(b)];i+=b
    j=R-1;pp=[(0,j,4,8,2),(0,j,2,4,2),(0,j,3,6,2)];qq=[(0,j,8,8,3),(0,j,6,6,3)]+([(0,j-1,6,8,3),(0,j-1,4,6,3)] if j>1 else [])
    if K.tail:pp=[(0,R,4,8,2),(0,R,2,4,2)];qq=[(0,j,6,8,3),(0,j,4,6,3)]
    for p in pp:
        for q in qq:
            for a in range(1,m):out.append(({'p':p,'q':q},low+['p']*a+['q']*(m-a),[1,2,3]+['p','q']+H))
    return out
class Prover:
    def __init__(s,K,budget,log,maxdepth=30,lib=(),forced=None,R=None):
        s.K=K;s.f0=list(forced if forced is not None else K.forced);s.lib={};s.T=time.time();s.b=budget;s.done=[];s.open=[];s.pts=[];s.maxd=maxdepth;s.log=log;s.wit=[];s.X={};s.st=0;s.seedl=list(lib)
    def ctx(s,L):
        """extra factors m+const or m+l_i+off valid on the whole cell"""
        f=list(s.f0);c=Cell(L);G=eng2.setup(c,f);cand=[]
        if len(L[0])<=3:
            for x in list(range(1,7))+[(i,o) for i in range(5) for o in range(-2,6)]:
                while len(G)>1:
                    a=c.l[x[0]]+x[1] if isinstance(x,tuple) else c.one*x
                    R=eng2.divm(c,G,a)
                    if R is None:break
                    G=R;f.append(x)
        key=tuple(f)
        if key not in s.X:s.X[key]=Ctx(key,len(G)-1)
        return s.X[key]
    def addwit(s,L,why):
        if why[0]!='sign' or eng2.LAST[0] is None:return 0
        n=0
        for x in witness(eng2.LAST[0]):
            l=tuple(int(t[0]+sum(c*v for c,v in zip(t[1:],x))) for t in L)
            if l not in s.wit:s.wit.append(l);n+=1
        return n
    def run(s,L,d=0,hist=(),again=0,wd=0):
        if time.time()-s.T>s.b:s.open.append((L,'time'));return
        k=len(L[0])-1
        if k==0:s.pts.append(tuple(t[0] for t in L));return
        X=s.ctx(L)
        if X.forced not in s.lib:s.lib[X.forced]=[F for f,F in s.seedl if f==X.forced]
        lib=s.lib[X.forced];S=points(L,90);far=farpts(L);far+=[l for l in s.wit if l not in far and coords(L,l)][-12:];r=[sum(good(X,l,F) for l in S)/len(S) for F in lib];r=[x if x<1 else (1+frate(X,far,F))/2 for x,F in zip(r,lib)];cand=[i for i in range(len(r)) if r[i]==1];tried=[];ps=0
        if X.n==0:s.done.append((L,X.forced,None,'product'));return
        if cand:
            cell=Cell(L);ps=10**7;nwit=0
            for i in cand[:6]:
                ok,why=eng2.prove(L,X.forced,lib[i],cell)
                if ok:s.done.append((L,X.forced,lib[i],why));return
                nwit+=s.addwit(L,why)
                tried.append(str(why)[:70])
                if why[0]=='sign':ps=min(ps,why[2])
            if nwit and wd<6:return s.run(L,d,hist,again,wd+1)
        if again<(3 if k<=1 else 2) and (not cand or (d%3==0)):
            bF=lib[int(np.argmax(r))] if r else None;pool=[l for l in S if bF is None or cand or not good(X,l,bF)];pool.sort(key=sum);random.shuffle(pool);sm=pool[:14]
            if len(sm)<5:sm=random.sample(S,min(14,len(S)))
            cf=configs(s.K,X.n,s.K.R,d>0 or again>0,small=k<=1)
            near=[]
            for i in sorted(range(len(lib)),key=lambda i:-r[i])[:5]:
                F=lib[i];nodes=[1,2,3]+list(range(4,s.K.R+1))+list(F['par'])+[x for x in cf[0][2] if isinstance(x,tuple)]
                V=[F['par']]
                for nm,z in F['par'].items():
                    if z[2]:V+=[{**F['par'],nm:(z[0],z[1],a,b,z[4])} for a,b in ((max(1,z[2]-1),z[3]),(z[2]+1,z[3]),(z[2],max(1,z[3]-2)),(z[2],z[3]+3),(2*z[2],2*z[3]))]+[{**F['par'],nm:(a,b,z[2],z[3],z[4])} for a in range(s.K.R) for b in range(a+1,s.K.R) if (a,b)!=z[:2]]
                rs=random.Random(s.st);rs.shuffle(V);near+=[(v,F['base'],nodes) for v in V[:8]]
            if X.n>s.K.R+1:cf=cfg2(s.K,X.n,s.K.R)*2+cf
            random.shuffle(cf)
            if len(X.forced)>len(s.f0):cf=[(p,b,n+[('L',0,o) for o in range(2,6) if ('L',0,o) not in n]) for p,b,n in cf]
            cf=near[:6]+cf
            Z=search(X,sm,cf,far=far,more=S,seed=s.st,tlimit=30 if k>2 else 30);s.st+=1;new=[]
            for sc,F in Z[:25]:
                if F in lib:continue
                z=sum(good(X,l,F) for l in S)/len(S);z=z if z<1 else (1+frate(X,far,F))/2;zp=sum(good(X,l,F) for l in pool)/max(1,len(pool));bonus=0
                if z==1:
                    ok,why=eng2.prove(L,X.forced,F)
                    if ok:lib.append(F);s.done.append((L,X.forced,F,why));print('  '*d+'closed',L if k<3 else '',round(time.time()-s.T),file=s.log,flush=True);return
                    if why[0]!='sign':continue
                    s.addwit(L,why)
                    bonus=1-why[2]/max(1,why[3])
                new.append((zp+z/2+bonus,zp,z,F))
            new.sort(key=lambda t:-t[0])
            if new and new[0][1]>=.4:
                for q in new[:2]:lib.append(q[3])
                print('  '*d+'new n=%d'%X.n,L if k<3 else '',[round(float(x),2) for x in new[0][:3]],new[0][3]['par'],new[0][3]['base'],round(time.time()-s.T),file=s.log,flush=True);return s.run(L,d,hist,again+1)
        if d>=s.maxd:s.open.append((L,'depth',tried));return
        best=None
        for nm,(A,B) in splits(L):
            if nm[0]=='0' and k>1 and hist[-4:]==(nm,)*4:continue
            v=(.1 if nm[0]=='0' else 0)
            for Y,w in ((A,0),(B,.8)):
                XX=s.ctx(Y) if len(Y[0])>1 else X
                if XX.forced!=X.forced:v+=.9;continue
                if cand:
                    b=10**7;cY=Cell(Y)
                    for i in cand[:3]:
                        ok,why=eng2.prove(Y,X.forced,lib[i],cY)
                        if ok:b=0;break
                        if why[0]=='sign':b=min(b,why[2])
                    v+=1-min(1,b/max(1,ps))-(1 if b>=ps else 0)
                else:
                    P=points(Y,40);fY=farpts(Y);fY+=[l for l in s.wit if coords(Y,l)][-12:];f=0
                    for F in lib:
                        z=sum(good(X,l,F) for l in P)/len(P)
                        if z==1:z=(1+frate(X,fY,F))/2
                        f=max(f,z)
                        if f==1:break
                    v+=f+(.3 if nm[0]=='0' and w==0 else 1)*(f==1)+(w if f==1 and nm[0]=='0' else 0)
            if best is None or v>best[0]:best=(v,nm,A,B)
        print('  '*d+'split',best[1],round(float(best[0]),2),[round(float(x),2) for x in r],tried[:2],L if k<=2 else '',round(time.time()-s.T),file=s.log,flush=True)
        for Y in best[2:]:s.run(Y,d+1,hist+(best[1],))
