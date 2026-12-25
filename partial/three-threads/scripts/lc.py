from flint import fmpz_poly, fmpq, fmpq_poly, arb, ctx
from math import comb, factorial
from fractions import Fraction
import sys, itertools
from multiprocessing import Pool
ctx.prec=300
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
def zs(c):
    c=c[:]
    while c[-1]==0:c.pop()
    assert c[0]==0; p=fmpz_poly(c[1:])
    r=[]
    for f,m in p.factor()[1]:
        for z,_ in f.complex_roots():
            if not z.imag.contains(0): return None
            r+=[(z.real,str(f))]*m
    return sorted(r,key=lambda t:float(t[0].mid()))
def inter(a,b): # len b = len a +1 ; weak
    def le(x,y):
        if x[1]==y[1] and x[0].overlaps(y[0]): return 0
        if x[0]<y[0]: return 1
        if x[0]>y[0]: return -1
        raise Exception
    if len(b)!=len(a)+1: return 'deg'
    if not a: return 'strict'
    v=[le(b[i],a[i]) for i in range(len(a))]+[le(a[i],b[i+1]) for i in range(len(a))]
    return 'FAIL' if min(v)<0 else 'weak' if min(v)==0 else 'strict'
def f(k): return k,{n:zs(r) for n,r in rows(k,NN).items()}
NN=int(sys.argv[1])
if __name__=="__main__":
    for k in range(1,5):
        R=rows(k,7)
        for n in range(k,8): assert R[n]==brute(n,k),(n,k)
    print("rows = brute force n<=7")
    Z=dict(map(f,range(3,NN+1)))
    bad=[];tot=0
    for n in range(4,NN):
        for k in range(3,n+1):
            for k2 in range(3,n+2):
                r=inter(Z[k][n],Z[k2][n+1]);tot+=1
                if r!='strict':bad.append((n,k,k2,r))
    print(tot,"triples; non-strict:",[b for b in bad if b[0]<=5]); big=[b for b in bad if b[0]>5]; print("n>5:",len(big),big[:20])
