"""(a,b^K), last corner.  T := (N_l-(1-t)N_{l-c})/t = c * sum_i C(K-1,i)C(d+1,i+1) W_{delta_i}; H = x f_K + (n+a+1) sum w_i psi_i . psi_i=[2,i+1]+[b+i+2,b+K]"""
from ratio import *
from math import prod
from base import om
def Hf(a,b,K):
    p=[Q(0)];d=a-b
    for j in range(K+1):
        c=Q(comb(K,j)*factorial(K),factorial(j))
        for i in range(j):c*=d-i
        p=padd(p,[c*x for x in fac(list(range(1,j+1))+list(range(b+j+1,b+K+1)))])
    return p
def wdec(a,b,K):
    cols=[pm([Q(a+1),Q(1)],fac(list(range(2,i+2))+list(range(b+i+2,b+K+1)))) for i in range(K)]+[fac(range(1,K+1))]
    cols=[c+[Q(0)]*(K+1-len(c)) for c in cols];h=Hf(a,b,K);return solve(cols,h+[Q(0)]*(K+1-len(h)))
if __name__=="__main__":
    # formula for T: Omega_H(m)-Omega_A(m) = const * (T-products)(m-1)
    for K in (2,3,4):
        for a,b in ((7,4),(9,3),(6,5)):
            l=(a,)+(b,)*K;A=l[:-1]+(b-1,);d=a-b;r=set()
            for m in range(1,9):
                n=m-1;v=Q(0)
                for i in range(K):
                    e=list(range(2,i+2))+list(range(b+i+2,b+K+1))+[a+1];v+=comb(K-1,i)*comb(d+1,i+1)*prod(n+x for x in e)
                base=prod(n+x for x in range(1,a+1))*Q(prod(factorial(n+b) for _ in range(K)),prod(factorial(n+i) for i in range(1,K+1)))*prod((n+x) for x in F(b,K))
                r.add(Q(om(l,m)-om(A,m))/(v*base))
            print(K,l,'constant ratio:',len(r)==1)
    for K in (2,3,4,5):
        R=collections.Counter()
        for b in range(1,14):
            for a in range(b+1,b+16):
                w=wdec(a,b,K);d=a-b;t=[Q(comb(K-1,i)*comb(d+1,i+1)) for i in range(K)]
                g=[i for i in range(K) if i<=d];R['w>=0',all(x>=0 for x in w)]+=1
                R['t/w decreasing',all(t[i]*w[i+1]>=t[i+1]*w[i] for i in range(K-1))]+=1
        print(K+1,'rows',dict(R),[str(x) for x in wdec(10,6,K)])
