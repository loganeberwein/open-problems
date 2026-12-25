# Independent exact check for shapes (l1,l2,l3,1): Omega(m+1)*K = sum s_i f_{beta_i}(m), s_i>=0, box conditions. Fractions only.
from fractions import Fraction as Q
from math import comb,factorial
from collections import Counter
import sys,re
from s4formulas import S
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
rg=lambda a,b:Counter(range(a,b+1))
def betas(a,b,c):
    B=[rg(1,a)+rg(1,b)+rg(1,c)+rg(1,1)]
    for u,v in((2,a+1),(1,b+1),(1,c+1),(1,2)):
        x=B[-1].copy();assert x[u]>0;x[u]-=1;x[v]+=1;B.append(+x)
    return B
def ev(b,m):
    p=1
    for a,k in b.items():p*=(m+a)**k
    return p
M=int(sys.argv[1]);n=0
srt=lambda b:sorted(b.elements())
def leg(B,L):
    b0=srt(B[0]);return all(len(srt(x))==len(b0) and max(x)<=L+1 and all(x[i]>0 for i in range(1,L+1)) and all(u<=w<=u+1 for u,w in zip(b0,srt(x))) for x in B)
def check(l,s,B,L):
    assert min(s)>=0 and leg(B,L),(l,s)
    pts=range(sum(l)+1) if sum(l)<=24 else (0,1,2,5,9)
    om=lambda m:det([[C(l[i]+m,m+i-j) for j in range(4)] for i in range(4)])
    r0=Q(sum(u*ev(x,0) for u,x in zip(s,B)))/om(0)
    assert r0>0 and all(r0*om(m)==sum(u*ev(x,m) for u,x in zip(s,B)) for m in pts),l
cnt=Counter()
for a in range(2,M+1):
    for b in range(2,a+1):
        for c in range(1,b+1):
            l=(a,b,c,1)
            if a==c:
                if a==2: continue   # (2,2,2,1): two columns
                K=rg(1,a)+rg(2,a)+rg(3,a)+Counter([a+1,a+1,a+2]);check(l,[a-3,3],[K+Counter([1]),K+Counter([2])],a+1);cnt['(l,l,l,1)']+=1
            elif a==b and c==1:
                if a==2: continue   # (2,2,1,1): two columns
                K=rg(1,a)+rg(2,a+1);check(l,[a**4-9*a*a+12,a**3+9*a*a-12*a-12,12*a],[K+Counter([1,1]),K+Counter([1,a+1]),K+Counter([2,a+1])],a);cnt['(a,a,1,1)']+=1
            else: check(l,S(Q(a),Q(b),Q(c)),betas(a,b,c),a);cnt['main']+=1
print("verified, all (l1,l2,l3,1) with 2<=l2<=l1<=",M,dict(cnt))
print("polynomial identity (n+1 points) for |lambda|<=24, five points beyond; box conditions and signs for all")
