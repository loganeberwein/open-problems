from ratio import *
from base import om
from collections import Counter
from flint import fmpq_poly,fmpq
def T(a,b,K,npts):
    l=(a,)*K+(b,);A=(a,)*(K-1)+(a-1,b);return [om(l,m)-om(A,m) for m in range(1,npts+1)]
def Y(a,b,K,n):
    d=a-b;s=Q(0)
    for j in range(K+1):
        c=Q(1)
        for i in range(j):c*=Q(d+i,i+1)
        p=1
        for x in range(j):p*=n+x
        u=p
        for x in range(a+j+1,a+K+1):u*=n+x
        v=p
        for x in range(a+j+2,a+K+1):v*=n+x
        s+=c*(u+(a+1)*(K-j)*v if j<K else u)
    return s
for a,b,K in ((6,3,2),(6,3,3),(7,5,3),(7,4,4)):
    n0=a*K+b;ys=T(a,b,K,n0+1);xs=list(range(n0+1));c=[Q(y)/ (Y(a,b,K,x) if Y(a,b,K,x) else 1) for x,y in zip(xs,ys)]
    # interpolate T(n) as polynomial, factor
    from functools import reduce as rd
    cf=[Q(y) for y in ys]
    for q in range(1,n0+1):
        for i in range(n0,q-1,-1):cf[i]=(cf[i]-cf[i-1])/q
    p=fmpq_poly([0])
    for i in range(n0,-1,-1):p=p*fmpq_poly([-i,1])+fmpq(cf[i].numerator,cf[i].denominator)
    u,fs=(p*p.denom() if False else p).factor() if hasattr(p,'factor') else (None,None)
    from flint import fmpz_poly
    z=fmpz_poly([int(x) for x in (p*p.denom()).coeffs()]);print((a,b,K),sorted([(int(f[0]),e) for f,e in z.factor()[1] if f.degree()==1 and f[1]==1]),[str(f) for f,e in z.factor()[1] if f.degree()>1])
    M=Counter({int(f[0]):e for f,e in z.factor()[1] if f.degree()==1 and f[1]==1})
    G=Counter()
    for i in range(1,K):G.update(range(i+1,a+2))
    G.update(range(K,a+1));G.update(range(K+2,b+2));G2=M.copy();G2.subtract(G);print('   minus prefactor:',{k:v for k,v in sorted(G2.items()) if v})
