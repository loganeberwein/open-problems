"""limit b->infinity with fixed gaps, k rows: G_lim(u) (degree n=C(k,2)) as nonnegative combination of prod (u+node), nodes 0,p1..pJ,1,
with at most k elements crossing every level (box condition). Feasibility by LP with margin, then the basis is solved in exact rationals."""
import sys,itertools,random,time,numpy as np
from fractions import Fraction as Q
from math import comb,factorial
from scipy.optimize import linprog
from flint import fmpz_poly,fmpz_mat,fmpq_mat,fmpq,fmpz_mpoly_ctx
def Gm(l,m):
    r=len(l);M=[]
    for a in range(r):
        row=[]
        for b in range(1,r+1):
            v=1
            for s in range(1,b):v*=m+a+1-s
            for s in range(b+1,r+1):v*=l[a]-a-1+s
            row.append(v)
        M.append(row)
    return int(fmpz_mat(M).det())
def glim(d):
    """G(d+l; u l)/l^n -> polynomial in u ; exact: homogeneous top part in (l,m)"""
    r=len(d);n=r*(r-1)//2
    # value at u: leading coefficient in l of G(d+l,u l), degree n : n-th difference
    pts=[]
    for u in range(n+1):
        pts.append(Q(sum((-1)**(n-i)*comb(n,i)*Gm([x+i for x in d],u*i) for i in range(n+1)),factorial(n)))
    A=fmpq_mat([[fmpq(u**j) for j in range(n+1)] for u in range(n+1)]).solve(fmpq_mat([[fmpq(p.numerator,p.denominator)] for p in pts]))
    return [Q(int(A[i,0].p),int(A[i,0].q)) for i in range(n+1)]
def pol(nodes,c):
    f=[Q(1)]
    for z,e in zip(nodes,c):
        for _ in range(e):f=[(f[i-1] if i else 0)+(z*f[i] if i<len(f) else 0) for i in range(len(f)+1)]
    return f
def cands(n,k,J,a):
    """count vectors (c0..c_{J+1}) with partial sums in windows [a_j,a_j+k]"""
    out=[]
    def rec(p,s):
        j=len(p)
        if j==J+1:
            h=n-s
            if 0<=h:out.append(p+(h,))
            return
        for t in range(max(s,a[j]),min(n,a[j]+k)+1):rec(p+(t-s,),t)
    rec((),0);return np.array(out)
def feas(g,k,nodes,a,exact=True):
    n=len(g)-1;D=cands(n,k,len(nodes)-2,a)
    if len(D)<n+1:return None
    pt=np.geomspace(.03,30,n+1);gv=np.log(sum(float(c)*pt**i for i,c in enumerate(g)))
    v=np.array([float(z) for z in nodes]);A=np.exp(D@np.log(v[:,None]+pt[None])-gv[None]).T;A=A/A.max(0)
    q,R=np.linalg.qr(A.T);h=np.linalg.solve(R.T,np.ones(n+1));w=np.ones(len(D))
    r=linprog(np.random.default_rng(0).random(len(D)),A_eq=q.T*30,b_eq=h*30,method='highs-ds',options=dict(time_limit=20))
    if r.status!=0:return False
    if not exact:return True
    S=np.argsort(-r.x)[:n+1]
    M=fmpq_mat(n+1,n+1,[fmpq(x.numerator,x.denominator) for i in range(n+1) for x in [T[i] for T in [pol(nodes,D[s]) for s in S]]])
    try:z=M.solve(fmpq_mat(n+1,1,[fmpq(x.numerator,x.denominator) for x in g]))
    except ZeroDivisionError:return 'singular'
    return 'exact' if min(z[i,0] for i in range(n+1))>=0 else 'inexact'
