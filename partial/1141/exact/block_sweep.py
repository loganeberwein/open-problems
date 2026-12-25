"""Blocks [N1,N2] from 1e29 to 1e2000, elementary principal-sum bound (no RH for zeta), exact omega_max,
Legendre-y-split survivor bound (need >=1, with K' = isqrt(N1-X-1))."""
from exact1141 import *
from sweep3 import legendre_lb
from math import ceil
J1 = {0:1,1:2,2:3,3:5,4:7,5:11,6:13,7:17,8:20,9:23,10:29,11:33,12:37,13:45}
def FA(N2,s,w):
    x=s*s; r=F(1,s-1); lx=log_hi(x); ls=log_hi(s)
    T0=LOG2_LO*F((x-2)**2,2*x)-log_hi(x+1)
    B=F(2,3)*(1+2*r+3*r**3)*(log_hi(4*N2)+F(5,3))+(1+lx)*r
    E=4*LOG2_HI*(s+(isqrt(s)+1)*ls/LOG2_LO)
    return T0-2*w*lx-B*s-E
def check(N1,N2):
    w=omega_max(N2); c=w-1
    s=int(ceil(F(23,10)*log_hi(4*N2)))
    while FA(N2,s,w)<=0: s+=1
    X=s*s; K=isqrt(N1-X-1); L1=(2*K+1)//(2*X)
    lb = (L1-J1[c]+1) if c in J1 else legendre_lb(L1,c)
    return lb>=1, s
N=10**29; cnt=fails=0
while N<10**500:
    N2=N*2 if N<10**100 else N*10
    ok,s=check(N,N2); cnt+=1
    if not ok: fails+=1; print("FAIL",N,flush=True)
    N=N2
print("blocks",cnt,"fails",fails,"last s",s)
