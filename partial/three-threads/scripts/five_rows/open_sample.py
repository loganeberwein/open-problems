"""random shapes from the open cells: certified root isolation (FLINT)"""
import json,random
from sturm5 import om
from math import comb
from flint import fmpz_poly
def realrooted(l):
    n=sum(l);w=[om(l,k) for k in range(n+1)];N=[sum((-1)**j*comb(n+1,j)*w[i-j] for j in range(i+1)) for i in range(n+1)];p=fmpz_poly(N)
    if p.gcd(p.derivative()).degree()>0:return False
    return all(r.imag.contains(0) and r.imag==0 for r,_ in p.complex_roots())   # certified isolation, real roots are returned as exactly real
J=json.load(open('five-row-cells.json'));R=random.Random(5);S=set()
for L in J['open']:
    k=len(L[0])-1
    for _ in range(20):
        x=[R.choice((0,0,1,1,2,3)) for _ in range(k)];l=tuple(t[0]+sum(c*v for c,v in zip(t[1:],x)) for t in L)
        if sum(l)<=70:S.add(l)
S=sorted(S);print('shapes sampled from open cells (|lambda|<=70):',len(S),'zeros real and distinct:',sum(realrooted(l) for l in S))
