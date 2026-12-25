import itertools,sys,time
import numpy as np
from scipy.optimize import linprog
from nd import *
def feas(l,grid,fixed_alpha=None):
    al,G=split(fpoly(l));e=G.degree();b=sorted(al);L=0
    while L+1 in b:L+=1
    lead=G[e];grid=sorted(set(float(g) for g in grid if 1<=g<=L+1))
    pts=list(itertools.combinations_with_replacement(grid,e));S=np.array([sorted(b+list(g)) for g in pts])
    sc=float(max(l[1],8));pol=np.array([np.poly([-x/sc for x in g])[::-1] for g in pts]);t=np.array([float(G[i]/lead)/sc**(e-i) for i in range(e+1)])
    w=np.maximum(1,np.abs(pol).max(1));A=(pol.T/w);n=0;best=9e9
    for k in range(len(pts)):
        ok=((S>=S[k]-1e-9)&(S<=S[k]+1+1e-9)).all(1)
        if ok.sum()<4:continue
        # minimise L1 residual
        m=ok.sum();E=e+1;c=np.r_[np.zeros(m),np.ones(2*E)]
        r=linprog(c,A_eq=np.hstack([A[:,ok],np.eye(E),-np.eye(E)]),b_eq=t,method='highs');n+=1
        if r.fun is not None and r.fun<best: best=r.fun;arg=pts[k]
        if best<1e-9:return e,len(pts),'yes',arg
    return e,len(pts),'best residual',best,arg
T=time.time()
for l,g in [((60,20,18,16),[1,2,3,5,9,13,17,19,21,40,61]),((100,30,29,28),[1,2,3,8,15,22,29,30,31,60,101]),((41,41,41,40),[1,2,3,8,20,30,40,41,42,43]),((12,4,4,4),list(range(1,14))),((14,5,4,4),list(range(1,16)))]:
    print(l,feas(l,g),round(time.time()-T),flush=True)
