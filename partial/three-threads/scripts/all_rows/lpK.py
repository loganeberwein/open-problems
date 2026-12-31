from ratio import *
from scipy.optimize import linprog
from collections import Counter
import numpy as np
def ms(l,K,a,e):
    c=Counter()
    for x in l:c.update(range(1,x+1))
    k=len(l)
    for i in range(1,k+1):
        c.subtract(range(1,i)) # (m+i-1)! in the denominator removes [1,i-1]
    c.update(F(a,K));c.update(e);assert all(v>=0 for v in c.values());return sorted(c.elements())
def valid(l,K,a,e):
    lo=[x-1 for x in ms(l,K,a,range(a+1,a+K+1))];hi=ms(l,K,a,range(1,K+1));E=ms(l,K,a,e);return all(x<=y<=z for x,y,z in zip(lo,E,hi))
def run(a,b,K,TT,show=False):
    l=(a,)*K+(b,);ref=tuple(x-2 for x in l);A=list(l);A[K-1]-=1
    ups=[x for u,v in zip(l,ref) for x in range(v+1,u+1)]+F(a,K)
    ec=[e for e in itertools.combinations(range(0,K+1),K) if e[0]==0 and valid(l,K,a,e)]
    res=[]
    for t in TT:
        q=[red(fac(ups+e),ref,t) for e in chain(a,K)];E=[red(fac(ups+list(e)),ref,t) for e in ec]
        H=red(rel(l,l,ref),ref,t);X=red(rel(tuple(A),l,ref),ref,t);h=solve(q,H)
        # X = sum_j lam_j*(partial sums) : x_j/h_j decreasing <=> X = c H + sum_{i<K} mu_i H_{<=i}, mu>=0, c free, minus sum g_k E_k
        cols=[];nm=[]
        for i in range(K):
            v=[Q(0)]*(K+1)
            for j in range(i+1):v=[p+h[j]*r for p,r in zip(v,q[j])]
            cols.append(v);nm.append('H<=%d'%i)
        for e,v in zip(ec,E):cols.append([-p for p in v]);nm.append('-E%s'%(e,))
        cols.append(H);S=[solve(q,c) for c in cols];x=solve(q,X)
        M=np.array([[float(s[i]/h[i]) for s in S] for i in range(K+1)]);sc=np.abs(M).max(axis=0);M=M/sc
        r=linprog(np.ones(len(cols))*0,A_eq=M,b_eq=[float(p/w) for p,w in zip(x,h)],bounds=[(0,None)]*(len(cols)-1)+[(None,None)],method='highs')
        res.append((float(t),r.status==0,[n for n,z in zip(nm,r.x) if z>1e-9] if r.status==0 else None))
    return ec,res
if __name__=="__main__":
    for a,b,K in ((6,4,2),(8,5,3),(8,7,3),(12,5,3),(10,6,4),(10,9,4),(12,8,5)):
        ec,r=run(a,b,K,TS);print((a,b,K),'E valid',ec,'all ok',all(x[1] for x in r));[print('    ',x) for x in r[::3]]
