import itertools
from fractions import Fraction as Q
from collections import Counter
import sympy as sp
from sym4b import h,m,l1,l2,l3
a=sp.symbols('a')
H=sp.factor(h.subs({l1:a,l2:a,l3:1})); print('h(a,a,1,1)=',H)
# Omega ~ prod_{i<=2}(m+i..m+a) * (m+1) stuff * h/...: recompute residual directly
import math
def C(n,k): return math.comb(n,k) if 0<=k<=n else 0
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
def om(L,mm): return det([[C(L[i]+mm,mm+i-j) for j in range(len(L))] for i in range(len(L))])
def multis(A):
    # b0 = 1^4 2^2..A^2 ; all with b0<=b<=b0+1 sorted : #1=4-i1 ..., raise j_v copies of v to v+1
    base=[4]+[2]*(A-1); out=[]
    for r in itertools.product(*[range(c+1) for c in base]):
        cnt=Counter()
        for v,(c,k) in enumerate(zip(base,r),1): cnt[v]+=c-k; cnt[v+1]+=k
        if all(cnt[i]>0 for i in range(1,A+1)): out.append(+cnt)
    return out
from scipy.optimize import linprog
import numpy as np
for A in range(2,8):
    L=(A,A,1,1);d=2*A+2;ms=multis(A)
    pts=[Q(-1)*Q(k)+Q(1,2) for k in range(0,A+2)]+[Q(k) for k in range(0,d+1-A-1)]
    pts=pts[:d+1]
    # interpolate Omega by polynomial via evaluation at integers m=0..d
    X=range(d+1); M=np.array([[float(np.prod([ (x+v)**c for v,c in b.items()])/om(L,x)) for b in ms] for x in X])
    r=linprog(np.zeros(len(ms)),A_eq=M,b_eq=np.ones(d+1),method='highs')
    print(A,len(ms),r.status,[(dict(ms[i]),round(v,3)) for i,v in enumerate(r.x) if v>1e-9] if r.status==0 else None)
