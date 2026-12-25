import itertools
from math import comb
def mu(n):
    r=1;p=2
    while n>1:
        if n%p==0:
            n//=p
            if n%p==0:return 0
            r=-r
        p+=1
    return r
def divs(n): return [d for d in range(1,n+1) if n%d==0]
def rows(k,N):
    """D_{n,k} coefficient lists, n<=N, via log-derivative recursion for f_n(q)"""
    Q=N+1; out={}
    jM={j:[sum(mu(d)*q**(j//d) for d in divs(j)) for q in range(Q+1)] for j in range(k,N+1)}
    c={m:[sum(jM[j][q] for j in divs(m) if j>=k) for q in range(Q+1)] for m in range(1,N+1)}
    f=[[1]*(Q+1)]
    for n in range(1,N+1):
        f.append([sum(c[m][q]*f[n-m][q] for m in range(1,n+1))//n for q in range(Q+1)])
    for n in range(k,N+1):
        out[n]=[sum((-1)**j*comb(n+1,j)*f[n][r-j+1] for j in range(r+1)) for r in range(n)]
    return out
def brute(n,k):
    c=[0]*n
    for p in itertools.permutations(range(n)):
        s=set();ok=True
        for i in range(n):
            if i not in s:
                l=0;j=i
                while j not in s:s.add(j);j=p[j];l+=1
                if l<k:ok=False;break
        if ok:c[sum(p[i]>p[i+1] for i in range(n-1))]+=1
    return c
