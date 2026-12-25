"""Tail, n >= N_T, using ONLY: GRH for chi_D (via LM Prop 1(2), formula (5)) + elementary facts:
  w! <= n ;  theta(y) <= y log 4 (primorial <= 4^y) ;  psi(t) >= (t-2)log2 - log(t+1) (central binomial) ;
  prod_{i=2}^{c+1} (1-1/p_i) >= 1/(2c+1) ;  Legendre sieve.  Here x = s^2, s = ceil(k*lambda), lambda = log 4n."""
from exact1141 import *
from math import factorial, ceil
def W(n):
    w=0
    while factorial(w+1)<=n: w+=1
    return w
def tail_ok(n, kfac=F(23,10)):
    lam=log_hi(4*n); s=int(ceil(kfac*lam)); x=s*s; w=W(n); c=w-1
    r=F(1,s-1); lx=log_hi(x); ls=log_hi(s)
    T0=LOG2_LO*F((x-2)**2,2*x)-log_hi(x+1)
    B=F(2,3)*(1+2*r+3*r**3)*(lam+F(5,3))+(1+lx)*r
    E=2*2*LOG2_HI*(s+(isqrt(s)+1)*ls/LOG2_LO)          # 2 psi(s) <= 2 log4 (s + sqrt(s) log2 s)
    FA=T0-2*w*lx-B*s-E
    K=isqrt(n-x-1); L1=(2*K+1)//(2*x)
    surv=F(L1,2*c+1)-2**c
    return FA>0 and surv>=1, FA>0, surv>=1, s, w
for e in [30,35,40,45,50,60,80,100,200,400,1000]:
    print(e, tail_ok(10**e)[:5])
