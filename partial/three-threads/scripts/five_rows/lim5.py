# five rows in the limit l->inf, fixed gaps. exact g; which 11-sets / lattice paths have nonnegative coefficients, one interior point
import itertools,random,sys,numpy as np
from fractions import Fraction as Q
from math import comb,factorial
from pat import Gnum
from scipy.optimize import linprog
from functools import lru_cache
@lru_cache(None)
def g_lim(d):
    r=len(d);N=r*(r-1)//2
    vals=[Gnum(tuple(l+x for x in d))+[0]*(N+1) for l in range(0,N+1)]
    return [Q(sum((-1)**(N-k-i)*comb(N-k,i)*vals[i][k] for i in range(N-k+1)),factorial(N-k)) for k in range(N+1)]
def terms(p,pairs,N):
    out=[]
    for i,j in pairs:
        f=[Q(1)]
        for x in [Q(0)]*i+[Q(1)]*j+[p]*(N-i-j):f=[(f[t-1] if t else 0)+(x*f[t] if t<len(f) else 0) for t in range(len(f)+1)]
        out.append(f)
    return out
def mat(d,p,pairs):
    g=g_lim(d);T=terms(p,pairs,len(g)-1);A=np.array([[float(a/b) for a,b in zip(t,g)] for t in T]).T;return A/A.max(0)
P36=[(i,j) for i in range(6) for j in range(6) if i+j<=10]
def sol(M):
    sv=np.linalg.svd(M,compute_uv=False);ok=sv[:,-1]>1e-13*sv[:,0];x=np.full(M.shape[:2],-1.)
    y=np.linalg.solve(M[ok],np.ones((ok.sum(),M.shape[1],1)));r=np.abs(np.einsum('nij,nj->ni',M[ok],y[...,0])-1).max(1);y=y[...,0];y[r>1e-6]=-1;x[ok]=y;return x
def lp(A):return linprog(np.zeros(A.shape[1]),A_eq=A,b_eq=np.ones(A.shape[0]),method='highs').status==0
if __name__=="__main__":
    random.seed(1);pats=[(1,3,1,12),(2,3,2,12),(1,1,1,1)]+[tuple(random.choice([1,1,2,3,5,12]) for _ in range(4)) for _ in range(40)]+[tuple(random.choice([1,2,4,30]) for _ in range(4)) for _ in range(17)]
    paths=[]
    for S in itertools.combinations(range(10),5):   # positions of p->L steps
        i,j=5,0;q=[(5,0)]
        for t in range(10):
            if t in S:j+=1
            else:i-=1
            q.append((i,j))
        paths.append(q)
    ix={q:i for i,q in enumerate(P36)};K=np.array([[ix[q] for q in x] for x in paths])
    grid=[Q(k,20) for k in (4,6,8,10,12,14,16,18,20,22,25,28,32,36,40,50,60)]
    cov=np.zeros((len(pats),len(paths)),int)
    for n,g in enumerate(pats):
        d=tuple(sum(g[i:]) for i in range(4))+(0,);mean=Q(sum(g),4);lpok=[]
        for c in grid:
            A=mat(d,1/(1+c*mean),P36)
            if lp(A):lpok.append(float(c))
            M=A[:,K].transpose(1,0,2);x=sol(M);cov[n]+=x.min(1)>-1e-7
        print(g,'LP range of c: %s'%([min(lpok),max(lpok)] if lpok else None),'paths ok',int((cov[n]>0).sum()),flush=True)
    c=(cov>0).sum(0);o=np.argsort(-c)[:5]
    for k in o:print(int(c[k]),'of',len(pats),''.join('H' if paths[k][t+1][1]>paths[k][t][1] else 'p' for t in range(10)),[pats[n] for n in range(len(pats)) if cov[n,k]==0][:8])
