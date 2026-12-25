# shapes (l1,l2,l3,2): decomposition, signs, box conditions exactly; the finitely many exceptions by exact Sturm sequences
from fractions import Fraction as Q
from math import comb,factorial
from collections import Counter
import sys
from s42formulas import S
from four_verify_lib import det,rg,ev,leg,C
M=int(sys.argv[1]);cnt=Counter();exc=[]
om=lambda l,m:det([[C(l[i]+m,m+i-j) for j in range(4)] for i in range(4)])
def check(l,s,B,L):
    assert min(s)>=0 and leg(B,L),(l,s)
    pts=range(sum(l)+1) if sum(l)<=24 else (0,1,2,5,9)
    r0=Q(sum(u*ev(x,0) for u,x in zip(s,B)))/om(l,0)
    assert r0>0 and all(r0*om(l,m)==sum(u*ev(x,m) for u,x in zip(s,B)) for m in pts),l
def betas(a,b,c):
    B=[rg(1,a)+rg(1,b)+rg(1,c)+rg(1,2)]
    for u,v in((2,a+1),(1,b+1),(2,c+1),(1,3),(1,2)):
        x=B[-1].copy();assert x[u]>0;x[u]-=1;x[v]+=1;B.append(+x)
    return B
import sympy as sp
t=sp.symbols('t')
def sturm(l):
    n=sum(l);w=[om(l,m) for m in range(n+1)]
    N=[sum((-1)**j*comb(n+1,j)*w[i-j] for j in range(i+1)) for i in range(n+1)]
    p=sp.Poly(N[::-1],t);d=p.degree();return p.count_roots()==d and sp.gcd(p,p.diff()).degree()==0,N[:d+1]
for a in range(3,M+1):
    for b in range(2,a+1):
        for c in range(2,b+1):
            l=(a,b,c,2)
            if a==c:
                if a>=7:
                    K=rg(1,a)+rg(2,a)+rg(3,a)+Counter([a+1,a+1,a+2]);check(l,[12,a*a-4*a-18,3*a+6],[K+Counter([1,1]),K+Counter([1,2]),K+Counter([2,3])],a+1);cnt['(l,l,l,2)']+=1
                else: exc.append(l)
            else:
                s=S(Q(a),Q(b),Q(c))
                if min(s)<0: exc.append(l);continue
                check(l,s,betas(a,b,c),a);cnt['main']+=1
print('verified for l1 <=',M,dict(cnt));print('exceptions:',len(exc))
for l in exc:
    r=sturm(l);assert r[0];print(l,'all zeros real and simple (exact Sturm count); N =',r[1])
