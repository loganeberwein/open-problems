import numpy as np, math
from sympy import jacobi_symbol, factorint
X=200000
lam=np.zeros(X+1)
from sympy import primerange
for p in primerange(2,X+1):
    pk=p
    while pk<=X: lam[pk]=math.log(p); pk*=p
def kron(D,n):
    # Kronecker symbol (D/n) for D>0 fundamental, n>=1
    if n==0: return 0
    r=1
    while n%2==0:
        n//=2
        if D%2==0: return 0
        r*= 1 if D%8 in (1,7) else -1
    return r*int(jacobi_symbol(D%n,n)) if n>1 else r
worst=1e9
for D in [5,8,12,13,17,21,24,28,29,33,37,40,41,44,56,57,60,61,85,105,173,5*7*11*13+0]:
    if D%4==1 or D%4==0 and (D//4)%4 in (2,3):
        chi=np.array([kron(D,n) for n in range(X+1)],dtype=float)
        a=lam*chi; n=np.arange(X+1)
        for x in [2,3,5,10,30,100,1000,10000,50000,200000]:
            S=float(np.sum(a[:x+1]*(1-n[:x+1]/x)))
            bound=-(math.sqrt(x)+1/x)*(2/3)*(math.log(D)+5/3)-math.log(x)
            worst=min(worst,(S-bound)/ (math.sqrt(x)*math.log(D)))
            if S<bound: print("VIOLATION",D,x,S,bound)
print("min normalized slack",worst)
