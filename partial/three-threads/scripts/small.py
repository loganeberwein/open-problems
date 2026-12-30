# remaining families: exact look at G
import sympy as sp
from sym4b import Gdet,m
l=sp.symbols('l');b=sp.symbols('b')
for nm,L in {'(b+1,b+1,b,b)':(l+1,l+1,l,l),'(b+1,b,b,b)':(l+1,l,l,l),'(b+2,b,b,b)':(l+2,l,l,l)}.items():print(nm,sp.factor(Gdet(L)))
print('(a,a,a,b)',sp.factor(Gdet((l,l,l,b))))
