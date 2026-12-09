import numpy as np, itertools
from scipy.optimize import minimize
def subsets(m):
    idx=np.arange(1<<m,dtype=np.uint32)
    return ((idx[:,None]>>np.arange(m,dtype=np.uint32))&1).astype(np.float64)
_cache={}
def getS(m):
    if m not in _cache:_cache[m]=subsets(m)
    return _cache[m]
def allpieces(A,w):
    """values of all (S,f) pieces; returns val array (2^m, m) with inf where infeasible"""
    m=len(w);S=getS(m)
    M=A*np.outer(w,w)
    E=0.5*np.einsum('ij,ij->i',S@M,S)
    ws=S@w
    cross=S@(A*w[None,:])   # cross[s,f]=sum_u in S A_fu w_u
    x=0.5-ws
    val=E[:,None]+x[:,None]*cross
    feas=(x[:,None]>=-1e-12)&(x[:,None]<=w[None,:]+1e-12)&(S==0)
    return np.where(feas,val,np.inf)
def minhalf(A,w):
    v=allpieces(A,w);return v.min()
def optimize(A,w0,iters=60,K=400,delta=0.05):
    m=len(w0);S=getS(m);w=w0.copy();cur=minhalf(A,w)
    for it in range(iters):
        v=allpieces(A,w)
        flat=v.ravel();k=min(K,flat.size);ids=np.argpartition(flat,k-1)[:k]
        ids=ids[np.isfinite(flat[ids])]
        sI=ids//m;fI=ids%m
        Ss=S[sI]
        def pv(w_):
            M=A*np.outer(w_,w_)
            E=0.5*np.einsum('ij,ij->i',Ss@M,Ss)
            x=0.5-Ss@w_
            cr=np.einsum('ij,ij->i',Ss,(A[fI]*w_[None,:]))
            return E+x*cr
        z0=np.append(w,cur)
        cons=[{'type':'ineq','fun':lambda z:pv(z[:-1])-z[-1]},
              {'type':'eq','fun':lambda z:z[:-1].sum()-1}]
        bnds=[(max(0,a-delta),min(1,a+delta)) for a in w]+[(None,None)]
        r=minimize(lambda z:-z[-1],z0,constraints=cons,bounds=bnds,method='SLSQP',options={'maxiter':50,'ftol':1e-13})
        wn=np.clip(r.x[:-1],0,None);wn/=wn.sum()
        nv=minhalf(A,wn)
        if nv>cur+1e-13:w,cur=wn,nv
        else:
            delta*=0.5
            if delta<1e-6:break
    return w,cur
