import itertools,sys,time
import numpy as np
from scipy.optimize import linprog
from nd import *
def test(l,base=None):
    """is Omega(m+1) a nonneg combination of f_beta with beta0<=beta<=beta0+1, beta0=union [1,l_i]?"""
    al,G=split(fpoly(l));e=G.degree();L=l[0];b0=np.array(sorted(x for a in l for x in range(1,a+1)))
    if e==0:return 'product'
    pts=[]
    for q in itertools.combinations_with_replacement(range(1,L+2),e):
        s=np.array(sorted(al+list(q)))
        if (s>=b0).all() and (s<=b0+1).all():pts.append(q)
    if not pts:return 9.
    sc=float(max(l[1],4));P=np.array([np.poly([-x/sc for x in q])[::-1] for q in pts]);t=np.array([float(G[i]/G[e])/sc**(e-i) for i in range(e+1)])
    w=np.abs(P).max(1);A=(P.T/w)/np.maximum(np.abs(t)[:,None],1e-12);E=e+1;n=len(pts)
    return linprog(np.r_[np.zeros(n),np.ones(2*E)],A_eq=np.hstack([A,np.eye(E),-np.eye(E)]),b_eq=np.ones(E),method='highs').fun
for tail in ((1,),(2,),(1,1),(1,1,1),(2,1),(2,2)):
    y=[];no=[];pr=[]
    for a in range(2,11):
        for b in range(max(2,tail[0]),a+1):
            for c in range(max(2,tail[0]),b+1):
                l=(a,b,c)+tail
                if len(l)>a and len(l)>4: continue
                r=test(l); (pr if r=='product' else y if r<1e-8 else no).append(l)
    print('tail',tail,'feasible',len(y),'product',len(pr),'infeasible',len(no),no[:14],flush=True)
