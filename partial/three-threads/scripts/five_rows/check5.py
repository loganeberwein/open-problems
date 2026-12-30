"""Independent check of five-row-cells.json. Uses none of the search or prover code.
 A) coverage: the generating functions of the cells, single shapes and one-long-row families add up to that of ALL five-row partitions (exact, at random rational points)
 B) for random shapes of every cell, exact rationals: binomial determinant = product * forced * sum of terms, coefficients solved from scratch and >=0, box condition, Omega compared
 C) single shapes: Sturm count (sturm5.py)      usage: python3 check5.py [samples per cell]"""
import json,sys,random
from fractions import Fraction as Q
from math import comb,factorial
from collections import Counter
from flint import fmpq_mat,fmpq
J=json.load(open(sys.argv[2] if len(sys.argv)>2 else 'five-row-cells.json'));ns=int(sys.argv[1]) if len(sys.argv)>1 else 6;R=random.Random(12345)
def C(a,b):return comb(a,b) if 0<=b<=a else 0
def det(M):
    M=[[Q(x) for x in r] for r in M];d=Q(1);n=len(M)
    for i in range(n):
        p=next((r for r in range(i,n) if M[r][i]!=0),None)
        if p is None:return Q(0)
        if p!=i:M[i],M[p]=M[p],M[i];d=-d
        d*=M[i][i]
        for r in range(i+1,n):
            f=M[r][i]/M[i][i]
            for c in range(i,n):M[r][c]-=f*M[i][c]
    return d
def omega(l,m):return det([[C(l[i]+m,m+i-j) for j in range(5)] for i in range(5)])
# --- A
def gf(cell,z):
    k=len(cell[0])-1;v=Q(1)
    for i in range(5):v*=z[i]**cell[i][0]
    for j in range(1,k+1):
        w=Q(1)
        for i in range(5):w*=z[i]**cell[i][j]
        v/=1-w
    return v
MUS=[[a,b,c,d] for a in (1,2,3) for b in range(1,a+1) for c in range(1,b+1) for d in range(1,c+1)]
def coverage(extra=()):
    for t in range(3):
        z=[Q(R.randint(2,40),41) for _ in range(5)];full=Q(1);p=Q(1)
        for i in range(5):p*=z[i];full*=1/(1-p)
        full*=p
        s=sum((gf(c['cell'],z) for c in J['cells']),Q(0))+sum((gf(c,z) for c in J['open']),Q(0))
        for l in J['points']:s+=gf([[x] for x in l],z)
        for mu in MUS:s+=gf([[4,1]]+[[x,0] for x in mu],z)     # (a,mu), a>=4
        for a in range(1,4):
            for mu in MUS:
                if mu[0]<=a:s+=gf([[a]]+[[x] for x in mu],z)     # at most three columns: Theorem 3.5
        if s!=full:return False
    return True
# --- B
def nodes(c,l):
    def f(x):
        if isinstance(x,int):return Q(x)
        if isinstance(x,list):return Q(l[x[1]]+x[2])
        i,j,k,E,c0=c['par'][x];c0=Q(*c0) if isinstance(c0,list) else Q(c0)
        return c0+(Q(k*l[j],l[i]-l[j]+E) if k else 0)
    return f
def check(c,x):
    l=[a[0]+sum(u*v for u,v in zip(a[1:],x)) for a in c['cell']];f=nodes(c,l)
    if not all(p>=q for p,q in zip(l,l[1:])) or l[4]<1:return 'not a partition'
    M=Counter()
    for i in range(5):
        for t in range(i+1,l[i]+1):M[Q(t)]+=1
        for t in range(l[i]+1,i+1):M[Q(t)]-=1
    for a in c['forced']:M[Q(l[a[0]]+a[1]) if isinstance(a,list) else Q(a)]+=1
    base=sorted(f(y) for y in c['base']);T=[sorted(f(y) for y in t) for t in c['terms']];n=len(base)
    def full(e):
        K=M.copy()
        for v in e:K[v]+=1
        if any(v<0 for v in K.values()):return None
        return sorted(K.elements())
    # exact identity at n+2 values of m: Omega(m+1) = kappa * prod(m+a, a in M+forced) * sum c_t prod(m+b, b in t)
    def prodM(m):
        v=Q(1)
        for a,e in M.items():v*=(m+a)**e
        return v
    ms=list(range(1,n+3));y=[omega(l,m)/prodM(m) for m in ms];sup=[]
    def pr(t,m):
        v=Q(1)
        for b in t:v*=m+b
        return v
    A=[[pr(t,m) for t in T] for m in ms[:n+1]];q=lambda v:fmpq(v.numerator,v.denominator)
    sol=fmpq_mat(n+1,n+1,[q(v) for r in A for v in r]).solve(fmpq_mat(n+1,1,[q(v) for v in y[:n+1]]));co=[Q(int(sol[i,0].p),int(sol[i,0].q)) for i in range(n+1)]
    if min(co)<0:return 'negative coefficient'
    if sum(a*pr(t,ms[-1]) for a,t in zip(co,T))!=y[-1]:return 'identity'
    B0=full(base)
    if B0 is None:return 'multiset'
    F=[full(t) for t in T]
    if any(b is None or len(b)!=len(B0) for b in F):return 'multiset'
    L=min(next(L for L in range(10**6) if L+1 not in S) for S in map(set,F))   # largest L with [1..L] inside every term
    for b in F:
        if any(not(u<=v<=u+1) for u,v in zip(B0,b)):return 'box'
        if b[0]<1 or b[-1]>L+1:return 'range'
    return None
if __name__=="__main__":
    print('A) coverage identity of generating functions:',coverage(),'| cells',len(J['cells']),'single shapes',len(J['points']),'open cells',len(J['open']))
    bad=Counter();N=0
    for i,c in enumerate(J['cells']):
        k=len(c['cell'][0])-1
        for s in range(ns):
            x=[0]*k if s==0 else [R.choice((0,0,1,2,3,5,9,20) if s<ns-1 else (0,10,60)) for _ in range(k)];w=check(c,x);N+=1
            if w:bad[(i,w)]+=1
    print('B) random shapes checked',N,'failures',sum(bad.values()),list(bad.items())[:6])
    from sturm5 import realrooted
    r=[realrooted(tuple(l)) for l in J['points']];print('C) single shapes with real distinct zeros:',sum(r),'of',len(r))
