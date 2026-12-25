from exact1141 import *
from sweep import J2
ODD=[p for p in PRIMES if p>2]
def legendre_lb(L, c):
    """exact lower bound for survivors in L consecutive integers after deleting one class mod each of
    <= c odd primes: max over y of min over j of  L*D_j - 2^j - sum_{c-j smallest odd primes >= y}(L/l+1)"""
    if c > 60:                                  # full Legendre over the c smallest odd primes (worst case)
        D=F(1)
        for l in ODD[:c]: D*=1-F(1,l)
        return L*D-2**c
    best=None
    for yi in sorted(set(list(range(0, min(c,40)+1))+[c])):        # y = ODD[yi]: small part = odd primes < y
        worst=None; D=F(1)
        for j in range(0, min(c,yi)+1):
            if j>0: D*=1-F(1,ODD[j-1])
            big=ODD[yi:yi+(c-j)]
            g=L*D-2**j-sum(F(L,l)+1 for l in big)
            worst=g if worst is None or g<worst else worst
        best=worst if best is None or worst>best else best
    return best
def check(N1,N2):
    w=omega_max(N2); c=w-1
    s=lemmaA_s(N2,w); X=max(s*s, X_small(c))
    K=isqrt(N1-1); L2=(2*K+1)//(2*X)
    if c in J2: return L2>=J2[c], F(L2-J2[c])
    lb=legendre_lb(L2,c); return lb>=2, lb
if __name__=="__main__":
    N=6*10**17; cnt=0; fails=0; worst=None
    while N<10**30:
        N2=N*101//100+1 if N<10**20 else N*2
        ok,m=check(N,N2); cnt+=1
        if not ok: fails+=1; print("FAIL",N)
        if worst is None or m<worst[0]: worst=(m,N)
        N=N2
    print("intervals",cnt,"fails",fails,"min margin",float(worst[0]),"at",worst[1])
