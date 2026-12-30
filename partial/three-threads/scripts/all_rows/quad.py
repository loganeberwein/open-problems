"""is there a homogeneous quadratic relation among K,A,B with coefficients of degree <= D in t?  (exact nullspace)"""
from modrel import *
for nme,L in dict(two=[(12,8),(14,6)],abb=[(a,b,b) for b in range(5,15) for a in range(b+2,35) if a+2*b<=44 and 2*b>=10],aab=[(a,a,b) for a in range(7,20) for b in range(4,a-1) if 2*a+b<=44]).items():
    R=collections.Counter()
    for l in L:
        c,d=corners(l);K,A,B=[fmpz_poly(P(x)) for x in (rem(rem(l,c),d),rem(l,c),rem(l,d))]
        q=[x*y for x,y in itertools.combinations_with_replacement((K,A,B),2)];deg=max(p.degree() for p in q)
        for D in (1,2,3):
            if 6*(D+1)+2>deg+D+1:R[D,'too small']+=1;continue
            ns=nullsp([[int(x) for x in p.coeffs()] for p in q],D);R[D,len(ns)]+=1
    print(nme,len(L),dict(R))
