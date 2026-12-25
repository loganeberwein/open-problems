# four rows: is Omega in the box of beta_0 = rows [1,l_i]?  exact-ish LP (scaled), grid with all integers for small shapes, mixed for larger
import itertools,random,sys,time
import numpy as np
from scipy.optimize import linprog
from pat import Gnum
def test(l,grid=None):
    r=len(l);L=l[0];b=sorted(x for i in range(r) for x in range(i+1,l[i]+1)); lo=[j for i in range(r) for j in range(1,i+1)];e=len(lo)
    if min(l[i]-i for i in range(r))<0:return 'small'
    g=Gnum(l);assert len(g)==e+1
    grid=grid or range(1,L+2); a=np.array(sorted(b+lo))
    # admissible gamma: counting function test
    top=max(b+[L+1]);cb=np.array([sum(x<=t for x in b) for t in range(top+2)]);cl=np.array([sum(x<=t for x in lo) for t in range(top+2)])
    pts=[]
    for q in itertools.combinations_with_replacement(grid,e):
        cq=np.searchsorted(q,np.arange(top+2),side='right')
        # beta<=alpha+1 : N_beta(t+1)>=N_alpha(t)
        if (cq[1:]+cb[1:]>=cl[:-1]+cb[:-1]).all() and (cq<=cl).all(): pts.append(q)
    sc=float(max(l[1],4));P=np.array([np.poly([-x/sc for x in q])[::-1] for q in pts]);t=np.array([float(g[i])/float(g[e])/sc**(e-i) for i in range(e+1)])
    w=np.abs(P).max(1);A=(P.T/w)/np.maximum(np.abs(t)[:,None],1e-12);E=e+1;n=len(pts)
    res=linprog(np.r_[np.zeros(n),np.ones(2*E)],A_eq=np.hstack([A,np.eye(E),-np.eye(E)]),b_eq=np.ones(E),method='highs')
    return res.fun
if __name__=="__main__":
    T=time.time();M=int(sys.argv[1]);yes=[];no=[]
    for l in itertools.product(range(M,3,-1),repeat=4):
        if list(l)!=sorted(l,reverse=True):continue
        f=test(l);(yes if f<1e-8 else no).append((l,f))
    print('beta0 box feasible',len(yes),'infeasible',len(no),round(time.time()-T));print([x[0] for x in no][:60])
