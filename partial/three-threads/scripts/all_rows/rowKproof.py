"""(a^K,b), row K corner, all K:  (1-t)N_A = sum_j (1-e_j t) h_j W(eta_j) - g0 W(E),  e_0>=...>=e_K, g0>=0 (0 for b<K).
 checks: closed forms for upsilon (cases I, II, probabilistic), e_j, g0; the identity itself on values of Omega; monotonicity."""
from fractions import Fraction as Q
from math import factorial,comb,prod
from collections import Counter
from base import om
def fall(x,i):return prod(x-l for l in range(i))
def rise(x,i):return prod(x+l for l in range(i))
def ups(a,b,K,j):
    d=a-b
    if b>=K-1:
        s=b-K+1;c=d+s+j-2;return sum(Q(fall(K-j,i)*rise(s,i),fall(K-1,i)*rise(c+1,i)) for i in range(K-j+1))/(K*c)
    r=K-1-b;return sum(Q(fall(r,i)*fall(j-1,i),fall(K-1,i)*fall(d+j-3,i)) for i in range(min(r,j-1)+1))/(K*(d+j-2))
def prob(a,b,K,j):
    d=a-b;return sum(Q(comb(j-1,N)*comb(K-j,b-N),comb(K-1,b))*Q(1,d-1+N) for N in range(0,min(b,j-1)+1))/K
def coeffs(a,b,K):
    d=a-b
    if d==1:
        if b>=K:return [Q(0)]*(K+1),Q(factorial(K+1))
        pi=[None]+[Q(comb(K-j,b),comb(K-1,b)) for j in range(1,K+1)]          # limit of (d-1) K upsilon_j
        return [Q(a*(K+1),b*K)*((j*pi[j] if j else 0)+(b-j)*pi[j+1]) for j in range(K)]+[Q(0)],Q(0)
    u=[None]+[ups(a,b,K,j) for j in range(1,K+1)]
    e=[Q(d-1,b)*(a*(K+1)*((j*u[j] if j else 0)+(b-j)*u[j+1])-b) for j in range(K)]+[Q(d-1,a-1)]
    return e,factorial(K+1)*(1-K*(d-1)*u[1])
def f(a,K,j,n):return prod(n+s for s in list(range(1,j+1))+list(range(a+j+1,a+K+1)))
def h(a,b,K):
    d=a-b;return [Q(b*factorial(K),a)*comb(d+j-1,j) for j in range(K)]+[Q((a+K)*factorial(K),a)*comb(d+K-1,K)]
def B(a,b,K,n):
    r=Q(factorial(n+b),factorial(n+K))
    for i in range(1,K+1):r*=Q(factorial(n+a),factorial(n+i-1))
    for s in range(1,K):r*=(n+a+s)**(K-s)
    return r
if __name__=="__main__":
    R=Counter()
    for K in range(2,8):
        for b in range(1,14):
            for d in range(1,14):
                a=b+d
                if a<2:continue
                if d>=2:
                    u=[None]+[ups(a,b,K,j) for j in range(1,K+1)]
                    R['recursion',all((a-K-1+j)*j*u[j]+(K-j)*(d+j-1)*(u[j+1] if j<K else 0)==1 for j in range(1,K+1))]+=1
                    if b<=K-1:R['probabilistic form',all(u[j]==prob(a,b,K,j) for j in range(1,K+1))]+=1
                    R['upsilon decreasing',all(u[j]>=u[j+1] for j in range(1,K))]+=1
                e,g=coeffs(a,b,K);R['e decreasing',all(e[i]>=e[i+1] for i in range(K))]+=1;R['g0>=0',g>=0]+=1
                if b<K:R['g0=0 for b<K',g==0]+=1
                else:R['g0 product',g*fall(a-1,K)==factorial(K+1)*fall(b,K)]+=1
                if a*K+b<=80:
                    hh=h(a,b,K);l=(a,)*K+(b,);A=(a,)*(K-1)+(a-1,b);H=lambda n:B(a,b,K,n)*sum(x*f(a,K,j,n) for j,x in enumerate(hh))
                    k=Q(om(l,1))/H(1);ok=True
                    for m in range(1,2*K+5):
                        v=H(m)-B(a,b,K,m-1)*sum(e[j]*hh[j]*f(a,K,j,m-1) for j in range(K+1))-g*B(a,b,K,m)*prod(m+i for i in range(K));ok&=k*v==om(A,m) and k*H(m)==om(l,m)
                    R['identity',ok]+=1
    for x in sorted(R.items(),key=str):print(x)
