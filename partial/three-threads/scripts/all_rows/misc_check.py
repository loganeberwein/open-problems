from lim import *
from base import om
from corner_all import Np,rem
from pairs import signs
from math import prod
# product over cells for arithmetic progressions
ok=True
for k in range(2,8):
    for l0 in range(1,5):
        for de in range(4):
            l=[l0+de*(k-i) for i in range(1,k+1)]
            for m in range(0,6):
                v=Q(1)
                for i in range(1,k+1):
                    for j in range(1,l[i-1]+1):
                        c=k+j-i;v*=Q((m+c if c<=l[i-1] else (de+1)*m+c),c)
                ok&=(v==om(l,m))
print('cell product for arithmetic progressions, k<=7:',ok)
# order of vanishing at u=-1 and value at 0 for two row lengths
from sympy import symbols,factor_list,Rational
u=symbols('u')
for s in range(1,5):
    for r in range(1,5):
        if s+r<=7:
            bad=False
            for d in (r,r+1,r+3):
                g=glim([d]*s+[0]*r);f=factor_list(sum(Rational(c.numerator,c.denominator)*u**i for i,c in enumerate(g)))[1]
                e=dict((str(a),b) for a,b in f).get('u + 1',0);bad|=(e!=s*(s-1)//2+r*(r-1)//2) or g[0]==0
            print((s,r),'forced power exact' if not bad else 'DIFFERENT',end='; ')
print()
cnt=0;co=si=0
for a in range(2,14):
    for b in range(1,a):
        for s in range(1,8):
            for r in range(1,8):
                if a*s+b*r>36:continue
                l=(a,)*s+(b,)*r;
                cnt+=1
                from base import N
                P=lambda x:fmpz_poly(N(x)) if x else fmpz_poly([1])
                l1=rem(l,s-1);l2=rem(l,s+r-1);K=rem(l1,s+r-1);q=P(l1)*P(l2)-P(K)*P(l);co+=all(c<=0 for c in q.coeffs());si+=signs(q)
print('two corners, |lambda|<=36, at most 14 rows:',cnt,'-Q coefficients nonnegative',co,'Q>=0 on x<0',si)
