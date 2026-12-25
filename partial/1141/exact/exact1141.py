"""Exact-rational verification for Erdos #1141 (GRH case), sharpened version.
All arithmetic is in fractions.Fraction / int. Logarithms enter only through certified
rational bounds from the atanh series  log z = 2*sum_{i>=0} u^(2i+1)/(2i+1),  u=(z-1)/(z+1),
with tail <= u^(2m+1)/((2m+1)(1-u^2)).  No floating point is used in any decision."""
from fractions import Fraction as F
from math import isqrt
from sympy import primerange, factorint

TERMS = 40
def _log_z(z):            # z in [1,2]: returns (lo, hi) with lo <= log z <= hi
    u = (z - 1) / (z + 1); u2 = u * u; s = F(0); pw = u
    for i in range(TERMS):
        s += pw / (2 * i + 1); pw *= u2
    lo = 2 * s
    hi = lo + 2 * pw / ((2 * TERMS + 1) * (1 - u2))
    return lo, hi
LOG2_LO, LOG2_HI = _log_z(F(2))
def log_bounds(y):
    y = F(y); assert y > 0
    k = 0
    while y >= 2: y /= 2; k += 1
    while y < 1: y *= 2; k -= 1
    lo, hi = _log_z(y)
    return (k * LOG2_LO + lo, k * LOG2_HI + hi) if k >= 0 else (k * LOG2_HI + lo, k * LOG2_LO + hi)
def log_hi(y): return log_bounds(y)[1]
def log_lo(y): return log_bounds(y)[0]

PRIMES = list(primerange(2, 200000))
def omega_max(N):
    """largest omega(n) for n <= N (primorial bound)"""
    prod, w = 1, 0
    for p in PRIMES:
        if prod * p > N: return w
        prod *= p; w += 1

GAMMA_TERM = F(4620, 100000)   # >= gamma + 2 - log(4 pi) = 0.0461914...  (Davenport ch.12; LM eq.(1))

_E_cache = {}
def E_upper(s):
    """upper bound for 2*sum_{m<=s} Lambda(m)(1 - m^2/s^2): contribution of even prime powers (x=s^2)"""
    if s in _E_cache: return _E_cache[s]
    tot = F(0)
    for m in range(2, s + 1):
        f = factorint(m)
        if len(f) == 1:
            p = next(iter(f)); tot += log_hi(p) * (1 - F(m * m, s * s))
    _E_cache[s] = 2 * tot
    return 2 * tot

def lemmaA_F(N, s, w):
    """Exact lower bound for  x/2 - C1 sqrt x - 2 w log x - B sqrt x - E(x)  at x = s^2, X0 = s^2 - 1,
    conductor f <= 4N.  If this is > 0, then (GRH) some prime p <= s^2, p not dividing 2n, has chi(p)=1."""
    assert s >= 5
    x = s * s
    r = F(1, s - 1)                       # >= 1/sqrt(X0) since X0 = s^2-1 > (s-1)^2
    C1 = GAMMA_TERM + F(184, 100) * r
    lx = log_hi(x)                         # >= log x >= log X0
    B = F(2, 3) * (1 + 2 * r + 3 * r ** 3) * (log_hi(4 * N) + F(5, 3)) + (1 + lx) * r
    return F(x, 2) - C1 * s - 2 * w * lx - B * s - E_upper(s)

def lemmaA_s(N, w):
    """least s >= 5 with lemmaA_F > 0 (the check is only ever used at the returned s)"""
    lo, hi = 5, 6
    while lemmaA_F(N, hi, w) <= 0: hi *= 2
    while lo < hi:                         # bisection only to locate; correctness rests on final check
        m = (lo + hi) // 2
        if lemmaA_F(N, m, w) > 0: hi = m
        else: lo = m + 1
    assert lemmaA_F(N, lo, w) > 0
    return lo

def chi5(p): return 1 if p % 5 in (1, 4) else -1
def chi8(p): return 1 if p % 8 in (1, 7) else -1
def X_small(c):
    """f in {5,8}: n has <= c odd prime factors, so among the first c+1 odd primes with chi=1 one is
    coprime to n.  Returns an upper bound for that prime (max over the two characters)."""
    out = 0
    for chi in (chi5, chi8):
        cnt = 0
        for p in PRIMES[1:]:
            if chi(p) == 1:
                cnt += 1
                if cnt == c + 1: out = max(out, p); break
    return out

# ---- RH-for-zeta-free variant: compute the principal sum exactly from below -----------------
_T0_cache = {}
def T0_lower(s):
    """certified lower bound for sum_{m<=x} Lambda(m)(1-m/x), x=s^2 (finite exact sum; no RH used)"""
    if s in _T0_cache: return _T0_cache[s]
    x = s * s; tot = F(0)
    for p in primerange(2, x + 1):
        lp = log_lo(p); pk = p
        while pk <= x:
            tot += lp * (1 - F(pk, x)); pk *= p
    _T0_cache[s] = tot
    return tot

def lemmaA_F2(N, s, w):
    """GRH needed only for chi_D (D>0).  Positive => prime p<=s^2, p not | 2n, chi(p)=1."""
    x = s * s; r = F(1, s - 1); lx = log_hi(x)
    B = F(2, 3) * (1 + 2 * r + 3 * r ** 3) * (log_hi(4 * N) + F(5, 3)) + (1 + lx) * r
    return T0_lower(s) - 2 * w * lx - B * s - E_upper(s)

def lemmaA_s2(N, w):
    s = 5
    while lemmaA_F2(N, s, w) <= 0: s += 1
    return s
