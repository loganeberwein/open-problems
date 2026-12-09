# Exact check (Fractions): min half-density of weighted blow-up of base graph A with weights w
# using the 'at most one fractional vertex' reduction. Demo: C5 uniform -> exactly 1/50.
from fractions import Fraction as F
import itertools
def minhalf(A,w):
    m=len(w);best=None
    for mask in range(1<<m):
        S=[i for i in range(m) if mask>>i&1];ws=sum((w[i] for i in S),F(0));x=F(1,2)-ws
        E=sum(w[i]*w[j] for i in S for j in S if i<j and A[i][j])
        for f in range(m):
            if f in S or x<0 or x>w[f]:continue
            v=E+x*sum(w[u] for u in S if A[f][u])
            if best is None or v<best:best=v
    return best
C5=[[1 if (i-j)%5 in(1,4) else 0 for j in range(5)] for i in range(5)]
print(minhalf(C5,[F(1,5)]*5), F(1,50))
