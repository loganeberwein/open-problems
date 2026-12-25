# Independent exact check of the three-row theorem. Python integers/Fractions only.
# For l1>=l2>=l3>=1, l2>=2, not l1=l2=l3:  f(m)=Omega_lambda(m+1) = K^-1 * sum_k c_k f_{beta_k}(m), c_k>=0
from fractions import Fraction as Q
from math import comb,factorial
from collections import Counter
import sys
def det3(M): a,b,c=M; return a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])+a[2]*(b[0]*c[1]-b[1]*c[0])
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def coef(l1,l2,l3):
    c0=Q((l1+1)*(l1+2)*(l1-l2)*(l1-l3)*(l1*l2-l1*l3+l1-l2-1),l1**2*(l1-1))
    n1=(l1**4*l2*l3-l1**4*l3+l1**3*l2**3-3*l1**3*l2*l3**2+5*l1**3*l2*l3-l1**3*l2-l1**3*l3**2-l1**3*l3-3*l1**2*l2**3*l3+l1**2*l2**3+4*l1**2*l2**2*l3**2-6*l1**2*l2**2*l3-l1**2*l2*l3**2+3*l1**2*l2*l3-l1**2*l2+l1**2*l3**2+2*l1**2*l3+l1*l2**3*l3-2*l1*l2**3+2*l1*l2**2*l3**2-2*l1*l2*l3**2-l1*l2*l3+2*l1*l2+2*l2**3*l3-2*l2*l3)
    n2=(l1**3*l3+l1**2*l2**2+l1**2*l2+l1**2*l3**2+2*l1**2*l3-l1*l2**2*l3-2*l1*l2*l3**2-l1*l2*l3-2*l2**2*l3-2*l2*l3)
    return c0,Q(n1,l1**2*l2*(l1-1)),Q(n2,l1**2*l2),Q(2*(l2+1),l1)
def betas(l1,l2,l3):
    r=lambda a,b:Counter(range(a,b+1))
    b0=r(1,l1)+r(1,l2)+r(1,l3); out=[b0]
    for a,c in((2,l1+1),(1,l2+1),(1,l3+1)):
        b=out[-1].copy(); assert b[a]>0,(l1,l2,l3); b[a]-=1; b[c]+=1; b+=Counter(); out.append(b)
    return [sorted(b.elements()) for b in out]
def ev(b,m):
    p=1
    for a in b:p*=m+a
    return p
M=int(sys.argv[1]);cnt=0
for l1 in range(2,M+1):
    for l2 in range(2,l1+1):
        for l3 in range(1,l2+1):
            if l1==l3: continue
            c=coef(l1,l2,l3); assert min(c)>=0
            B=betas(l1,l2,l3); n=l1+l2+l3
            assert all(len(b)==n and set(range(1,l1+1))<=set(b) and min(b)==1 and max(b)<=l1+1 for b in B)
            assert all(all(x<=y for x,y in zip(B[i],B[i+1])) for i in range(3))
            s=Counter(x-1 for x in B[3]); t=Counter(B[0]); assert s-t==Counter({0:1}) and t-s==Counter({1:1})   # beta_3 - 1 -> beta_0 is the single raise 0 -> 1
            K=factorial(l1+2)*factorial(l2+1)*factorial(l3)
            for m in ([0,1,2,3,7] if n>24 else range(n+1)):
                l=(l1,l2,l3); om=det3([[C(l[i]+m,m+i-j) for j in range(3)] for i in range(3)])
                assert K*om==sum(x*ev(b,m) for x,b in zip(c,B)),(l,m)
            cnt+=1
print("three-row decomposition verified for",cnt,"shapes with l1 <=",M,"(as polynomials for |lambda|<=24, at 5 points beyond)")
