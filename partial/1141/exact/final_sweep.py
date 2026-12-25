"""Final exact sweep (GRH for real characters chi_D, D>0, only).  For each interval [N1,N2]:
 w = omega_max(N2), c = w-1 (odd primes of n),  s = least s with lemmaA_F2(N2,s,w) > 0, X = max(s^2, X_small(c)),
 K' = isqrt(N1 - X - 1)  (so n - k^2 > X >= p for k <= K'),  L1 = (2K'+1)//(2X)  (terms of t = r1 mod 2p in [-K',K']),
 need  L1 >= J1[c]  (exact max-cover table)  or, for c > 13, legendre_lb(L1,c) >= 1."""
from exact1141 import *
from sweep3 import legendre_lb
J1 = {0:1,1:2,2:3,3:5,4:7,5:11,6:13,7:17,8:20,9:23,10:29,11:33,12:37,13:45}
def check(N1,N2):
    w=omega_max(N2); c=w-1
    s=lemmaA_s2(N2,w); X=max(s*s, X_small(c))
    K=isqrt(N1-X-1); L1=(2*K+1)//(2*X)
    if c in J1: return L1>=J1[c], L1-J1[c], s, X
    lb=legendre_lb(L1,c); return lb>=1, lb, s, X
if __name__=="__main__":
    import time,sys; t=time.time()
    N=5*10**8
    while True:
        N2=N*1001//1000+1
        if check(N,N2)[0]: break
        N=N2
    start=N                                   # first interval that passes; later ones may still fail
    rows=[]; cnt=fails=0; threshold=N
    while N<10**30:
        N2=N*1001//1000+1 if N<10**11 else (N*101//100+1 if N<10**20 else N*2)
        ok,m,s,X=check(N,N2); cnt+=1
        rows.append((N,N2,s,X))
        if not ok: fails+=1; threshold=N2; print("FAIL",N,flush=True)
        N=N2
    above=sum(1 for r in rows if r[0]>=threshold)
    print("sweep from",start,"intervals",cnt,"fails",fails,"secs",round(time.time()-t))
    print("threshold",threshold,"(start of the first interval after the last failure);",
          above,"intervals at or above it, none failing",flush=True)
    with open("intervals.txt","w") as f:
        for r in rows: f.write("%d %d %d %d\n"%r)
