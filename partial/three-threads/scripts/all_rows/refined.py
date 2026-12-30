from base import *
from functools import lru_cache
import sys,collections
sys.setrecursionlimit(10000)
def corners(l):return [i for i in range(len(l)) if i==len(l)-1 or l[i]>l[i+1]]
def rem(l,i):m=list(l);m[i]-=1;return tuple(x for x in m if x)
one=fmpz_poly([1]);T=fmpz_poly([0,1])
@lru_cache(None)
def F(l):
    """dict corner row -> refined polynomial (last entry in that corner)"""
    if sum(l)==1:return {0:one}
    out={}
    for c in corners(l):
        G=F(rem(l,c));out[c]=sum((g*T if d>c else g for d,g in G.items()),fmpz_poly([0]))
    return out
def prec(a,b):
    """a<<b : f=a, g=b real-rooted nonneg, zeros interlace with largest zero of b >= largest of a"""
    ra,rb=roots(a),roots(b)
    if ra is None or rb is None:return None
    return ra,rb
def ilseq(ra,rb,eps=1e-11):
    # ra<<rb: number of zeros in (x,0]: N_a<=N_b<=N_a+1
    ev=sorted([(z,0) for z in ra]+[(z,1) for z in rb],reverse=True)
    na=nb=0;i=0;le=lambda x,y:abs(x-y)<=eps*max(1e-300,abs(x))
    ev=[e for e in ev]
    while i<len(ev):
        j=i
        while j<len(ev) and le(ev[i][0],ev[j][0]):
            if ev[j][1]:nb+=1
            else:na+=1
            j+=1
        i=j
        if not(na<=nb<=na+1):return False
    return True
if __name__=="__main__":
    R=collections.Counter();mx=int(sys.argv[1])
    for n in range(2,mx+1):
        for k in range(1,n+1):
            for l in parts(n,k):
                f=F(l);assert n>12 or list(map(int,sum(f.values(),fmpz_poly([0])).coeffs()))==N(l)
                ks=sorted(f);r={c:roots(f[c]) for c in ks}
                for c in ks:
                    R['real',r[c] is not None]+=1
                    if r[c] is None and R['real',False]<5:print('not real',l,c,f[c])
                for a,b in itertools.combinations(ks,2):  # a above b : more descents for a
                    if r[a] is None or r[b] is None:continue
                    ok=ilseq(r[b],r[a]);R['pair',ok]+=1
                    if not ok and R['pair',False]<8:print('pair fails',l,a,b,r[a],r[b])
        print(n,dict(R),flush=True)
