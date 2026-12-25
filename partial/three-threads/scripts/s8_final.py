"""Exact counterexample: contraction does not interleave deletion for the rank-4 binary matroid S8.
Columns 1..8 are the vectors 1,2,4,8,14,13,11,15 of GF(2)^4. e = column 4, f = column 8. Cell weights of the row: 79,73,80,*,75,77,85,1.
Rest of the board: every column except f has N=1000 one-cell rows of weight 1; column f has shortage A=500. Both F's are q^A*(u + v q)."""
import itertools
from math import comb
from fractions import Fraction as Q
V=[1,2,4,8,14,13,11,15];w=[79,73,80,0,75,77,85,1];e,f=3,7;N,A=1000,500
def rank(S):
    b=[]
    for i in S:
        v=V[i]
        for x in b:v=min(v,v^x)
        if v:b.append(v)
    return len(b)
I=[set(S) for k in range(5) for S in itertools.combinations(range(8),k) if rank(S)==k]
def F(fam):
    o=[0,0]
    for S in fam:
        p=1
        for i in S:p*=w[i]
        k=A+(f in S);s=len(S-{f});o[f in S]+=p*comb(N,k-1)**s*comb(N,k)**(7-s)
    return o
con=F([S-{e} for S in I if e in S]);dele=F([S for S in I if e not in S])
x=-Q(124,100)*0 or None
zc,zd=Q(-con[0],con[1]),Q(-dele[0],dele[1])
print("independent sets:",len(I),"; zero of contraction =",float(zc),"; zero of deletion =",float(zd))
assert zd<zc<0
print("zc > zd exactly, so N_contraction(x)=1 > 0=N_deletion(x) for zd < x < zc: contraction does NOT interleave deletion")
