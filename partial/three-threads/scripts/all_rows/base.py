from math import comb,factorial
from fractions import Fraction as Q
from flint import fmpz_poly,fmpz_mat,fmpq
import itertools,random
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def om(l,m): # plane partitions of shape l, parts <= m ; Omega(m+1)
    r=len(l);return int(fmpz_mat([[C(l[i]+m,m+i-j) for j in range(r)] for i in range(r)]).det())
def numer(w,n):
    """numerator of sum w_m t^m over (1-t)^(n+1)"""
    N=[sum((-1)**j*comb(n+1,j)*w[i-j] for j in range(min(i,n+1)+1)) for i in range(len(w))]
    while N and N[-1]==0:N.pop()
    return N
def N(l):n=sum(l);return numer([om(l,m) for m in range(n+1)],n)
def roots(p):
    """real roots (sorted, floats) or None if not all real; repeated roots allowed"""
    q=fmpz_poly(p);out=[]
    if q.degree()<=0:return []
    for f,e in q.factor()[1]:
        for z,_ in f.complex_roots():
            if not z.imag==0:return None
            out+=[float(z.real.mid())]*e
    return sorted(out)
def interl(a,b,eps=1e-12):
    """roots a,b (sorted) interlace (weakly), degrees differ by <=1"""
    if len(a)<len(b):a,b=b,a
    if len(a)-len(b)>1:return False
    le=lambda x,y:x<=y+eps*abs(y)
    if len(a)==len(b)+1:return all(le(a[i],b[i]) and le(b[i],a[i+1]) for i in range(len(b)))
    f=lambda a,b:all(le(a[i],b[i]) for i in range(len(a))) and all(le(b[i],a[i+1]) for i in range(len(a)-1))
    return f(a,b) or f(b,a)
def parts(n,k,mx=None):
    if k==0:
        if n==0:yield ()
        return
    for a in range(min(n,mx or n),0,-1):
        for r in parts(n-a,k-1,a):yield (a,)+r
