import pickle,sympy as sp
from sym4b import m,l1,l2,l3,l,x,y,z
s=pickle.load(open('s42.pkl','rb'))
f=[sp.lambdify((l1,l2,l3),sp.fraction(e),'math') for e in s]
def neg(L):
    o=[]
    for i,g in enumerate(f):
        n,d=g(*L)
        if n*d<0:o.append(i)
    return o
A=[(a,a,c) for a in range(4,40) for c in range(3,a)];B=[(a,b,b) for a in range(4,40) for b in range(3,a)]
print('a=b>c>=3 fails',[(L,neg(L)) for L in A if neg(L)][:40],len(A))
print('a>b=c>=3 fails',[(L,neg(L)) for L in B if neg(L)][:40],len(B))
print('aa22',[(a,neg((a,a,2))) for a in range(3,12)]);print('a222',[(a,neg((a,2,2))) for a in range(3,12)])
for nm,v,i in (('a=b s4',(x+y+4,x+y+4,x+3),4),('a>b=c s3',(x+y+4,x+3,x+3),3)):
    n,d=sp.fraction(sp.factor(sp.cancel(s[i].subs(dict(zip((l1,l2,l3),v)),simultaneous=True))));print(nm,n,'/',d)
from scr4 import *
