# hook lambda=(p+2,1^(q+1)): -Q/t = sum_{mu, mu_1<=2} t^|mu| s_mu(1^p) s_mu(1^q)   (exact integers)
from math import comb as C
from refined import *
from corner_all import Np
def mul(a,b):
    r=[0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b): r[i+j]+=x*y
    return r
def add(a,b,s=1):
    n=max(len(a),len(b));return [(a[i] if i<len(a) else 0)+s*(b[i] if i<len(b) else 0) for i in range(n)]
def strip(a):
    a=list(a)
    while a and a[-1]==0:a.pop()
    return a
def KAB(l):
    l=tuple(l);cs=[i for i in range(len(l)) if i==len(l)-1 or l[i]>l[i+1]];c,d=cs
    r=lambda l,i:tuple(x for x in l[:i]+(l[i]-1,)+l[i+1:] if x)
    A=r(l,c);B=r(l,d);K=r(A,d);g=lambda s:[int(x) for x in Np(s)]
    return g(K),g(A),g(B),g(l)
def mq(l):
    K,A,B,H=KAB(l);q=strip(add(mul(K,H),mul(A,B),-1));assert not q or q[0]==0;return q[1:]
def ab(l):
    K,A,B,H=KAB(l);return strip(K),strip(add(A,K,-1))[1:],strip(add(B,K,-1))[1:]
def s2(i,j,p): # s_mu(1^p), mu'=(i,j) i>=j
    return C(p,i)*C(p,j)-(C(p,i+1)*C(p,j-1) if j else 0)
def rhs(p,q): return strip([sum(s2(m-j,j,p)*s2(m-j,j,q) for j in range(m//2+1)) for m in range(2*min(p,q)+1)])
if __name__=='__main__':
    ok=0
    for p in range(0,11):
        for q in range(0,11):
            assert mq((p+2,)+(1,)*(q+1))==rhs(p,q),(p,q);ok+=1
    print('hook Cauchy formula verified',ok)
    for b in range(2,6):
        print(b,[mq((a,b)) for a in range(b+1,b+7)])
