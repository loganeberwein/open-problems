"""exact polynomial check of the four identities (1-t) N_{l-c} = alpha N_l + beta k W_P + gam k W_R, for all shapes; and of the interlacing N_{l-c} << N_l"""
from math import prod,factorial
from flint import fmpz_poly,fmpq_poly,fmpq
from collections import Counter
from base import N,numer
import sys,re
def W(ms):
    n=len(ms);return fmpq_poly(fmpz_poly([int(x) for x in numer([prod(m+b for b in ms) for m in range(n+2)],n)]))
def mset(l,e):
    c=Counter()
    for x in l:c.update(range(1,x+1))
    c[1]-=2;c[2]-=1;c.update(e)
    assert all(v>=0 for v in c.values()),(l,e);return sorted(c.elements())
F=open('alphas.out').read().split('\n');AL={x.split(' ',1)[0]:x.split(' ',1)[1].replace('**','**') for x in F if x}
t=fmpq_poly([0,1]);
def coef(nme,a,b):
    s=a-b;q=lambda x,y:fmpq(int(x),int(y))
    if nme=='abb1':return -(fmpq(b+s+2)/(s*(a-2)*(a-1)))*(t*(s*(s-1)*(s-2)*(a+1))-3*(b-1)), fmpq_poly([-q(3*(s-1)*(a+2)*(3*b+2*s+1),2*(a-2)*(a-1))])
    if nme=='abb3':return -t*q((s+1)*(a+2)*(3*b+2*s+1),2*b*(b+1)), t*q(s*(b-1)*(s-1)*(s+1)*(a+2),4*b*(b+1))
    if nme=='aab3':return -t*((s+1)*(s+2)),fmpq_poly([0])
    if nme=='aab2':return -(t*(a*s*(s-1))+4)*q(3*b*(b-1),s*a*(a-2)*(a-1)), (t*(a*s*(s-1)*(s+1))-12*(b-1))*q((a+1)*(a+2),2*a*(a-2)*(a-1))
def alpha(nme,a,b):
    num,den=AL[nme],None;s=a-b
    class Tt:pass
    # expression = P(b,s,t)/Q(b,s[,t]) ; evaluate numerator and denominator separately
    e=AL[nme];depth=0;cut=None
    for i,ch in enumerate(e):
        depth+=(ch=='(')-(ch==')')
        if ch=='/' and depth==0:cut=i
    nu=eval(e if cut is None else e[:cut],dict(b=b,s=s,t=t));de=eval('1' if cut is None else e[cut+1:],dict(b=b,s=s,t=t))
    nu=nu if isinstance(nu,fmpq_poly) else fmpq_poly([nu]);
    return nu,(de if isinstance(de,fmpq_poly) else fmpq_poly([de]))
def check(nme,a,b):
    l=(a,b,b) if nme[:3]=='abb' else (a,a,b);A={'abb1':(a-1,b,b),'abb3':(a,b,b-1),'aab3':(a,a,b-1),'aab2':(a,a-1,b)}[nme];A=tuple(x for x in A if x)
    c=l[1] if nme[:3]=='abb' else a;P=mset(l,[c+1,c+1,c+2]);R=mset(l,[c+1,1,2]);k=fmpq(1)/fmpq(prod(factorial(l[i]-i+2) for i in range(3)))
    be,ga=coef(nme,a,b);nu,de=alpha(nme,a,b);NN=lambda x:fmpq_poly(fmpz_poly(N(x)))
    return (1-t)*NN(A)*de==nu*NN(l)+de*k*(be*W(P)+ga*W(R))
if __name__=="__main__":
    M=int(sys.argv[1])
    for nme in ('abb1','abb3','aab3','aab2'):
        S=[(a,b) for b in range(1,M) for a in range(b+1,M) if (a+2*b if nme[:3]=='abb' else 2*a+b)<=M and a>=3]
        r=Counter(check(nme,a,b) for a,b in S);print(nme,'shapes',len(S),dict(r),flush=True)
