from math import comb
from collections import Counter
def C(a,b): return comb(a,b) if 0<=b<=a else 0
def det(M):
    if len(M)==1:return M[0][0]
    return sum((-1)**j*M[0][j]*det([r[:j]+r[j+1:] for r in M[1:]]) for j in range(len(M)) if M[0][j])
rg=lambda a,b:Counter(range(a,b+1))
def ev(b,m):
    p=1
    for a,k in b.items():p*=(m+a)**k
    return p
srt=lambda b:sorted(b.elements())
def leg(B,L):
    b0=srt(B[0]);return all(len(srt(x))==len(b0) and max(x)<=L+1 and all(x[i]>0 for i in range(1,L+1)) and all(u<=w<=u+1 for u,w in zip(b0,srt(x))) for x in B)
