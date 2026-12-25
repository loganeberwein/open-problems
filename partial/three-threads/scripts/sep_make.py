# common separators: for each n in 6..127, dyadic y_1<...<y_{2d}<0 (d=n-3) with beta_i(k') < y_{2i-1} < alpha_i(k) < y_{2i} < beta_{i+1}(k') for ALL k,k'
import sys,json,time
from flint import fmpz_poly,arb,ctx
from math import comb
from multiprocessing import Pool
from lcrows import rows
ctx.prec=160
N=128
def zeros(c):
    p=fmpz_poly(c[1:-1]); r=[]
    for z,m in p.complex_roots():
        assert m==1 and z.imag.contains(0); r.append(float(z.real.mid()))
    return sorted(r)
def job(k):
    R=rows(k,N); return k,{n:R[n] for n in R if n>=6}
def zjob(a):
    k,n,c=a; return k,n,zeros(c)
def dy(a,b): # simple dyadic in (a,b), both <0, geometric middle
    import math
    m=-math.sqrt(a*b); w=min(b-a,-m); e=max(0,int(math.ceil(-math.log2(w)))+4); return int(round(m*2**e)) if e<1000 else None,e
if __name__=="__main__":
    t=time.time()
    with Pool(2) as P:
        A=dict(P.map(job,range(3,N+1),chunksize=1)); print("rows",time.time()-t,flush=True)
        ks=lambda n:[k for k in sorted({3,4,5,6,7,8,n//2,n//2+1,n}) if 3<=k<=n]
        Z={}
        for k,n,z in P.imap_unordered(zjob,[(k,n,A[k][n]) for n in range(6,N+1) for k in ks(n)],chunksize=4): Z.setdefault(n,[]).append(z)
    print("zeros",time.time()-t,flush=True)
    out={};mg=9
    import math
    for n in range(6,N):
        d=n-3; al=[(min(z[i] for z in Z[n]),max(z[i] for z in Z[n])) for i in range(d)]; be=[(min(z[i] for z in Z[n+1]),max(z[i] for z in Z[n+1])) for i in range(d+1)]
        ys=[]
        for i in range(d):
            assert be[i][1]<al[i][0] and al[i][1]<be[i+1][0],(n,i)
            ys+= [dy(be[i][1],al[i][0]),dy(al[i][1],be[i+1][0])]
            gap=math.log(be[i+1][0]/be[i][1]); mg=min(mg,abs(math.log(al[i][0]/be[i][1])/gap),abs(math.log(be[i+1][0]/al[i][1])/gap))
        out[n]=ys
    json.dump(out,open("separators.json","w")); print("smallest log-gap / local spacing",mg,time.time()-t)
