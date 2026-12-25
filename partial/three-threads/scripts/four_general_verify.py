# four rows, l4>=3: exact identity D*G = sum of 7 terms (5-variable polynomial identity), manifest signs on 8 cells covering l1-l3>=2*l4,
# box conditions, and an independent check of N_lambda against the determinant on all shapes with small parts
import pickle,sys
from flint import fmpz_mpoly_ctx,Ordering
from fractions import Fraction as Q
from four_verify_lib import det,rg,ev,leg,C
from math import comb
num=pickle.load(open('num4.pkl','rb'))
c5=fmpz_mpoly_ctx.get(('a','b','c','d','m'),Ordering.lex);a,b,c,d,m=c5.gens();L=[a,b,c,d]
def P(i):return sum((cf*a**k[0]*b**k[1]*c**k[2]*d**k[3] for k,cf in num[i]),c5.constant(0))
def pr(it):
    r=c5.constant(1)
    for t in it:r*=t
    return r
G=det([[pr([m+(i+1)-t for t in range(1,j+1)]+[L[i]-(i+1)+q for q in range(j+2,5)]) for j in range(4)] for i in range(4)])
S=[P(i) for i in range(7)];S[0]=S[0]*(a+1)*(a+2)*(a+3)*(a-b)*(a-c)*(a-d)
den=[a**3*(a-2)*(a-1)**2,a**3*b**2*(a-2)*(a-1)**2*(b-1)**2,a**3*b**2*c**2*(a-1)**2*(b-1)**2,a**3*b**2*c**2*d**2*(a-1)*(b-1),a**3*b**2*c**2*d**2,a**2*b*c*d,a]
D=a**3*b**2*c**2*d**2*(a-2)*(a-1)**2*(b-1)**2
B1,B2,B3,B4=m+a+1,m+b+1,m+c+1,m+d+1
T=[(m+1)**3*(m+2)**2*(m+3),(m+1)**3*(m+2)**2*B1,(m+1)**3*(m+2)*B1*B2,(m+1)**3*B1*B2*B3,(m+1)**2*B1*B2*B3*B4,(m+1)*(m+3)*B1*B2*B3*B4,(m+2)*(m+3)*B1*B2*B3*B4]
R=c5.constant(0)
for s,dn,t in zip(S,den,T):
    q,r=divmod(D,dn);assert r==0;R+=q*s*t
assert R==D*G;print('polynomial identity D*G = sum: True')
from region2 import t as cell
assert all(cell(p,7-p,0) is True for p in range(8));print('all coefficients nonnegative on the 8 cells 4(l1-l2)>=p*l4, 4(l2-l3)>=(7-p)*l4, l4>=3: True')
M=int(sys.argv[1]);n=neg=0
def betas(l):
    B=[rg(1,l[0])+rg(1,l[1])+rg(1,l[2])+rg(1,l[3])]
    for u,v in((3,l[0]+1),(2,l[1]+1),(2,l[2]+1),(1,l[3]+1),(1,3),(1,2)):
        x=B[-1].copy();assert x[u]>0;x[u]-=1;x[v]+=1;B.append(+x)
    return B
for w in range(3,M):
  for z in range(w,M+1):
    for y in range(z,M+1):
      for x in range(y,M+1):
        l=(x,y,z,w)
        if x==w:continue
        v=[Q(int(s(x,y,z,w,0)),int(q(x,y,z,w,0))) for s,q in zip(S,den)];ok=min(v)>=0
        if x-z>=2*w:assert ok,l
        if not ok:neg+=1;continue
        B=betas(l);assert leg(B,x),l
        om=lambda m:det([[C(l[i]+m,m+i-j) for j in range(4)] for i in range(4)])
        r0=sum(u*ev(q,0) for u,q in zip(v,B))/om(0);assert r0>0
        for mm in (range(sum(l)+1) if sum(l)<=22 else (1,2,5)):assert r0*om(mm)==sum(u*ev(q,mm) for u,q in zip(v,B)),l
        n+=1
print('shapes with 3<=l4, l1<=%d: %d verified in the box, %d with a negative coefficient (all have l1<l3+2*l4)'%(M,n,neg))
