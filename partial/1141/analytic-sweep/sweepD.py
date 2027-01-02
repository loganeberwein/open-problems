"""Exact sweep for Lemma A with Bach constant 13/10 (Proposition EF form):
F(s) = T0(s^2) - 2 w log x - (s + 1/s^2)((2/3) log 4N2 + 13/10) - log x - E(s).
Any s with F(s) > 0 is valid for Lemma A; s is searched upward from (previous s - 3)."""
import sys
from exact1141 import *
from final_sweep import J1
from sweep3 import legendre_lb
from fractions import Fraction as F
from math import isqrt, ceil
b=F(13,10)
_lx={}
def lxh(s):
    if s not in _lx: _lx[s]=log_hi(s*s)
    return _lx[s]
def FA(L,s,w):
    x=s*s; lx=lxh(s)
    T0 = T0_lower(s) if s<=170 else LOG2_LO*F((x-2)**2,2*x)-log_hi(x+1)
    E = E_upper(s) if s<=170 else 4*LOG2_HI*(s+(isqrt(s)+1)*log_hi(s)/LOG2_LO)
    return T0-2*w*lx-(F(s)+F(1,x))*(F(2,3)*L+b)-lx-E
iv=[]; N=5*10**8
while N<10**500:
    N2=N*1001//1000+1 if N<10**11 else (N*101//100+1 if N<10**20 else (N*2 if N<10**100 else N*10))
    iv.append((N,N2)); N=N2
part,parts=int(sys.argv[1]),int(sys.argv[2]); BASE=len(iv)//2
lo=BASE+(len(iv)-BASE)*part//parts; hi=BASE+(len(iv)-BASE)*(part+1)//parts
fails=[]; sprev=5
for (N1,N2) in iv[lo:hi]:
    w=omega_max(N2); c=w-1; L=log_hi(4*N2)
    s=max(5,sprev-3)
    while FA(L,s,w)<=0: s+=1
    sprev=s
    X=max(s*s,X_small(c)); K=isqrt(N1-X-1); L1=(2*K+1)//(2*X)
    ok=(L1>=J1[c]) if c in J1 else legendre_lb(L1,c)>=1
    if not ok: fails.append((N1,N2,s))
    if (N1-iv[lo][0])%1==0 and len(str(N1))%10==0: print('at',len(str(N1)),'digits s',s,flush=True)
print("part",part,"intervals",hi-lo,"of",len(iv),"fails",len(fails),
      "first",fails[0] if fails else None,"last",fails[-1] if fails else None,flush=True)
