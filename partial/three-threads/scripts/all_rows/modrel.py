"""H=N_l, A=N_{l-c}, K_i=N_{l-c-c_i}: polynomial relations r H + q A + sum s_i K_i = 0 of minimal degree"""
from refined import *
from corner_all import Np
from flint import fmpz_mat
def P(l): return [int(x) for x in Np(l)]
def nullsp(polys,deg):
    """basis of (p_j) with deg p_j<=deg_j, sum p_j polys_j=0"""
    degs=[deg]*len(polys) if isinstance(deg,int) else deg
    cols=[];m=max(len(p)+d for p,d in zip(polys,degs))
    for p,d in zip(polys,degs):
        for e in range(d+1):
            v=[0]*m
            for i,x in enumerate(p):v[i+e]=x
            cols.append(v)
    M=fmpz_mat([[c[i] for c in cols] for i in range(m)]);X,nu=M.nullspace();out=[]
    for j in range(nu):
        v=[X[i,j] for i in range(len(cols))];g=0
        for x in v:g=g.gcd(x) if g!=0 else abs(x)
        k=0;ps=[]
        for d in degs:ps.append(fmpz_poly([x//g for x in v[k:k+d+1]]));k+=d+1
        out.append(ps)
    return out
def rel(l,c,mx=6):
    A=rem(l,c);ks=[rem(A,i) for i in corners(A)];pol=[P(l),P(A)]+[P(k) for k in ks]
    for d in range(0,mx+1):
        n=nullsp(pol,d);n=[v for v in n if v[0]!=0]
        if n:return d,A,ks,n
    return None
if __name__=="__main__":
    for l in [(12,8),(12,7,7),(14,9,9),(12,12,7),(15,15,9),(16,12,8),(18,13,7),(17,17,12)]:
        for c in corners(l):
            r=rel(l,c)
            if r is None:print(l,c,None);continue
            d,A,ks,n=r;print(l,'remove row',c+1,'deg',d,'dim',len(n))
            if len(n)==1:
                for nm,p in zip(['H','A']+ks,n[0]):print('    ',nm,p.factor())
