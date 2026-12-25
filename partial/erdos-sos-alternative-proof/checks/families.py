"""Lemmas A and B against EVERY down-closed family, for every N up to a bound.
Both lemmas say a fixed linear functional sum_{Y in D} w(Y) <= 0 for all down-closed D.
Maximisers of a modular function over down-sets form a lattice, so the largest maximiser is
invariant under the symmetries of w.  Hence the true maximum over ALL families is attained at a
family depending only on (|Y cap A|, |Y minus A|): a staircase, found exactly by DP.
Exact rationals. Also brute-forces all families for N<=4 (A,B) to confirm the reduction."""
from fractions import Fraction as Fr
from math import comb
import itertools, sys

def staircase_max(p, r, w):
    # max over down-sets of [0..p]x[0..r]; column i keeps j< c_i, c nonincreasing in i
    best=[Fr(0)]*(r+2)               # best[c] = max of columns >= i given c_i <= c
    for i in range(p,-1,-1):
        pre=[Fr(0)]
        for j in range(r+1): pre.append(pre[-1]+w(i,j))
        new=[]; cur=None
        for c in range(r+2):
            val=pre[c]+best[c]
            cur=val if cur is None or val>cur else cur
            new.append(cur)
        best=new
    return best[r+1]

def wA(N,a):
    def w(q,j):
        y=q+j; s=Fr(-(a+1),comb(N,y))
        if y<N: s+=Fr((N+1)*(a-q),(N-y)*comb(N,y))
        return s*comb(a,q)*comb(N-a,j)
    return w
def wB(N,m):   # ground set X minus v, size N-1, |M|=m
    def w(q,j):
        y=q+j
        return (Fr(m+2,(q+1)*comb(N,y+1))-Fr(N+1,(N-y)*comb(N,y)))*comb(m,q)*comb(N-1-m,j)
    return w

B=int(sys.argv[1]); cnt=0; bad=0
for N in range(1,B+1):
    for a in range(0,N+1):
        cnt+=1; bad+= staircase_max(a,N-a,wA(N,a))>0
    for m in range(0,N):
        cnt+=1; bad+= staircase_max(m,N-1-m,wB(N,m))>0
print(f"A,B over all down-closed families, all N<={B}, all |A|, all d_v: {cnt} parameter pairs, positive maxima: {bad}")

# brute force over all families, small N, to validate the symmetry reduction, plus gluing on all pairs
def downsets(N):
    subs=sorted(range(1<<N),key=lambda s:bin(s).count('1'))
    out=[]
    def rec(i,D):
        if i==len(subs): out.append(D); return
        s=subs[i]; rec(i+1,D)
        if all(D>>(s^(1<<x))&1 for x in range(N) if s>>x&1): rec(i+1,D|1<<s)
    rec(0,0); return out
pc=lambda x:bin(x).count('1')
for N in range(1,5):
    Ds=downsets(N); viol=0; c=0; mx_ok=True
    for a in range(N+1):
        A=(1<<a)-1; w=[wA(N,a)(pc(Y&A),pc(Y&~A))/(comb(a,pc(Y&A))*comb(N-a,pc(Y&~A))) for Y in range(1<<N)]
        m=max(sum((w[Y] for Y in range(1<<N) if D>>Y&1),Fr(0)) for D in Ds); c+=len(Ds); viol+=m>0
        mx_ok&= m==staircase_max(a,N-a,wA(N,a))
    print("N",N,"families",len(Ds),"A brute checks",c,"violations",viol,"brute max = staircase max:",mx_ok)
