"""Theorems for all k, tested exactly for 2<=k<=9: (A) (a,b^K)  (B) (a^K,b)  (C) l_i=l+delta(k-i).  K=k-1, d=a-b.
Checks: Omega_l(m+1)/Omega_l(1) = normalised right side at more points than the degree; multisets nonnegative, box condition, range."""
from base import *
from collections import Counter
from math import prod
def fval(S,m):return prod((m+b for b in S),start=Q(1))
def box(k0,terms):
    """terms: Counters. beta0 = elementwise maximum is terms[0]; the smallest is used as base"""
    srt=[sorted(t.elements()) for t in terms];lo=srt[-1]
    if any(min(t.values())<0 for t in terms) or len({len(s) for s in srt})>1:return False
    if any(not u<=v<=u+1 for s in srt for u,v in zip(lo,s)):return False
    L=min(next(L for L in itertools.count() if L+1 not in S) for S in map(set,srt))
    return all(s[0]>=1 and s[-1]<=L+1 for s in srt)
def signed(*iv):
    c=Counter()
    for a,b in iv:
        for v in range(a,b+1):c[v]+=1
        for v in range(b+1,a):c[v]-=1
    return c
def add(c,L):
    d=Counter(c)
    for v in L:d[v]+=1
    return Counter({x:e for x,e in d.items() if e})
def ident(l,cs,terms):
    n=sum(l);ms=range(0,min(n,40)+2);v0=None
    for m in ms:
        r=sum(c*prod((Q(m+v,1)**e for v,e in t.items()),start=Q(1)) for c,t in zip(cs,terms));w=om(l,m)
        if v0 is None:v0=r/w
        if r!=v0*w:return False
    return v0>0
bad=[];cnt=Counter()
rf=lambda x,j:prod(x+i for i in range(j));ff=lambda x,j:prod(x-i for i in range(j))
for k in range(2,10):
    K=k-1
    for b in range(1,7):
        for d in range(0,8):
            a=b+d
            # A
            M=signed((1,a),*[(i,b) for i in range(2,k+1)]);F=[b+s for s in range(1,K) for _ in range(K-s)]
            J=min(K,d);cs=[comb(K,j)*factorial(K)//factorial(j)*ff(d,j) for j in range(J+1)];T=[add(M,F+list(range(1,j+1))+[b+s for s in range(j+1,K+1)]) for j in range(J+1)]
            ok=ident((a,)+(b,)*K,cs,T),box(k,T);cnt['A',ok]+=1
            if ok!=(True,True):bad.append(('A',k,a,b,ok))
            # B
            M=signed(*[(i,a) for i in range(1,K+1)],(k,b));F=[a+s for s in range(1,K) for _ in range(K-s)]
            cs=[Q(b,a)*(factorial(K)//factorial(j))*rf(d,j) for j in range(K)]+[Q(a+K,a)*rf(d,K)];T=[add(M,F+list(range(1,j+1))+[a+s for s in range(j+1,K+1)]) for j in range(K+1)]
            if d==0:cs,T=cs[:1],T[:1]
            ok=ident((a,)*K+(b,),cs,T),box(k,T);cnt['B',ok]+=1
            if ok!=(True,True):bad.append(('B',k,a,b,ok))
    for l0 in range(1,7):
        for de in range(0,5):
            l=tuple(l0+de*(k-i) for i in range(1,k+1));M=signed(*[(i,l[i-1]) for i in range(1,k+1)]);P=[Q(l[s-1]+t-s,de+1) for s in range(1,k+1) for t in range(s+1,k+1)]
            T=[add(M,P)];ok=ident(l,[1],T),box(k,T);cnt['C',ok]+=1
            if ok!=(True,True):bad.append(('C',k,l,ok))
print(cnt,'failures',len(bad),bad[:5])
