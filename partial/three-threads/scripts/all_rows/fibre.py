"""rank-3 fibre: with C(m)=prod (l_i+m)!/(m!(m+1)!(m+2)!) at reference l, functional phi_t(p)=sum C(m)p(m)t^m,
 relation p(m) m(m+1)(m+2) = t p(m+1) prod(m+l_i+1).  Reduce polynomials mod this to degree<=2 at a given t."""
from fractions import Fraction as Q
from math import comb,factorial
import itertools,sys,collections
def pm(a,b):
    r=[Q(0)]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):r[i+j]+=x*y
    return r
def padd(a,b,s=1):
    n=max(len(a),len(b));return [(a[i] if i<len(a) else Q(0))+s*(b[i] if i<len(b) else Q(0)) for i in range(n)]
def fac(bs):
    r=[Q(1)]
    for b in bs:r=pm(r,[Q(b),Q(1)])
    return r
def shift(p): # p(m+1)
    r=[Q(0)]*len(p)
    for i,c in enumerate(p):
        for j in range(i+1):r[j]+=c*comb(i,j)
    return r
def ev(p,x):
    r=Q(0)
    for c in reversed(p):r=r*x+c
    return r
def reduce(p,ref,t):
    p=list(p)
    while len(p)>1 and p[-1]==0:p.pop()
    while len(p)>3:
        k=len(p)-4;c=p[-1]/(1-t); mk=[Q(0)]*k+[Q(1)]
        # m^k*m(m+1)(m+2) - t (m+1)^k prod(m+l+1) = 0 , leading (1-t) m^{k+3}
        rel=padd(pm(mk,fac([0,1,2])),[t*x for x in pm(shift(mk),fac([x+1 for x in ref]))],-1)
        p=padd(p,[c*x for x in rel],-1);assert p[-1]==0
        while len(p)>1 and p[-1]==0:p.pop()
    return p+[Q(0)]*(3-len(p))
def Gdet(l): # Omega_l(m+1) / [prod (l_i+m)!/(m!(m+1)!(m+2)!)] as polynomial in m, 3 rows (l_3 may be 0)
    M=[]
    for i in range(1,4):
        row=[]
        for j in range(1,4):
            e=fac([i-s for s in range(1,j)]);c=Q(1)
            for s in range(j+1,4):c*=l[i-1]-i+s
            row.append([c*x for x in e])
        M.append(row)
    d=[Q(0)]
    for s in itertools.permutations(range(3)):
        sg=(-1)**sum(s[i]>s[j] for i in range(3) for j in range(i+1,3));d=padd(d,pm(pm(M[0][s[0]],M[1][s[1]]),M[2][s[2]]),sg)
    k=Q(1)
    for i in range(3):k/=factorial(l[i]-i+2) if l[i]-i+2>=0 else 1
    return [k*x for x in d]
def poly(l,ref):
    """Omega_l(m+1)/C_ref(m), ref_i<=l_i  -> polynomial"""
    r=Gdet(l)
    for a,b in zip(l,ref):r=pm(r,fac(range(b+1,a+1)))
    return r
if __name__=="__main__":
    from hooks import KAB
    from corner_all import Np
    l=(5,3,2);ref=(3,2,1);p=poly(l,ref);from_=[ev(p,Q(m))*factorial(3+m)*factorial(2+m)*factorial(1+m)/(factorial(m)*factorial(m+1)*factorial(m+2)) for m in range(5)]
    from base import om
    print(from_,[om(l,m) for m in range(5)])
