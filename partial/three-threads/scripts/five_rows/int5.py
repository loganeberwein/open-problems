# allowed interval for q=p/(1-p). b_a = coefficients of g in u^a(1+u)^(10-a). A: b5..b10, B: b5..b0 ; conditions f^(k)(-q)>=0, f_B^(k)(-1/q)>=0 (k>=1), and the joint k=0 condition
import itertools,random,numpy as np
from fractions import Fraction as Q
from math import comb
from lim5 import g_lim
def bvec(g):
    d=tuple(sum(g[i:]) for i in range(len(g)))+(0,);c=g_lim(d);N=len(c)-1
    # g(u)=sum b_a u^a (1+u)^(N-a): put u=s/(1-s): (1-s)^N g = sum b_a s^a
    return [sum(c[k]*(-1)**(a-k)*comb(N-k,a-k) for k in range(a+1)) for a in range(N+1)]
def der(f,k):return [f[i]*comb(i,k) for i in range(k,len(f))]
def maxshift(f): # largest q with all derivatives k>=1 of f nonneg at -q : smallest positive root over k of f^(k)(-x)
    best=(9e99,None)
    for k in range(1,len(f)-1):
        p=[float(v)*(-1)**i for i,v in enumerate(der(f,k))]
        r=[z.real for z in np.roots(p[::-1]) if abs(z.imag)<1e-9 and z.real>0]
        if r and min(r)<best[0]:best=(min(r),k)
    return best
def interval(b):
    qA,kA=maxshift(b[5:]);iB,kB=maxshift(b[5::-1]);qB=1/iB
    # joint: h(q)= -sum b_a (-q)^(a-5)*... >=0
    h=lambda q:sum(float(b[a])*(-q)**(a-5) for a in range(11))
    return qB,kB,qA,kA,h
if __name__=="__main__":
    print([str(x) for x in bvec((1,1,1,1))])
    import collections;C=collections.Counter();bad=[]
    V=[1,2,4,9,30]
    for g in itertools.product(V,repeat=4):
        b=bvec(g);qB,kB,qA,kA,h=interval(b);qs=np.geomspace(qB,qA,200) if qB<=qA else []
        j=[q for q in qs if h(q)>=0]
        st='ok' if len(j) else ('gap' if qB>qA else 'joint');C[st,kB,kA]+=1
        if st!='ok':bad.append((g,st,round(qB,4),round(qA,4)))
    print(C);print(len(bad),bad[:60])
