#!/usr/bin/env python3
"""
Erdos #203 -- complete census by period, and a rigorous non-covering bound.

usage:  python3 verify203.py L [head primes, default 5,7,11,13]
        python3 verify203.py selftest

For a period L this script
  1. computes G = gcd(2^L - 1, 3^L - 1) and factors it completely.  The prime factors are
     EXACTLY the primes p > 3 with h(p) | L  (h(p) = number of stripes = |<2,3> mod p|),
     i.e. every prime that any covering with period L could ever use.  No prime-size cutoff.
  2. prints W(L) = sum of 1/h(p)  (must be >= 1 for a covering to be possible at all).
  3. prints a rigorous lower bound on the fraction of the (k,l) grid left uncovered, valid for
     EVERY m:   min over residues of the head primes of
                U(head) - sum_{tail p} (1/h(p)) * max_{cosets D of Lam_p + M} (head-uncovered fraction in D)
     where M is the common period lattice of the head.  (Proof in the write-up.)
Needs sympy + numpy; gmpy2 strongly recommended for L > 10^6.

Restored from a Nov 2026 chat. Reproduces: L=5040 -> 0.2281; L=720720 with head 5,7,11,13,19 -> 0.1152.
The sweep over all L <= 120,000 was never preserved.
"""
import sys, math, itertools
from fractions import Fraction
import numpy as np
from sympy import factorint, divisors, n_order, isprime
try:
    from gmpy2 import mpz, gcd
except ImportError:
    mpz, gcd = int, math.gcd

def census(L, B=2 * 10**7):
    G = gcd(mpz(2)**L - 1, mpz(3)**L - 1)
    bits = int(G).bit_length()
    sieve = np.ones(B + 1, dtype=bool); sieve[:2] = False
    for i in range(2, int(B**0.5) + 1):
        if sieve[i]: sieve[i * i::i] = False
    primes = []
    for p in np.nonzero(sieve)[0].tolist():
        if p > 3 and (p - 1) % 2 == 0 and pow(2, L, p) == 1 and pow(3, L, p) == 1:
            assert G % p == 0
            while G % p == 0: G //= p
            primes.append(p)
    if G > 1:                                   # primes above B, if any
        for p in factorint(int(G)):
            assert isprime(p); primes.append(int(p))
    out = []
    for p in sorted(primes):
        a, b = n_order(2, p), n_order(3, p); h = a * b // math.gcd(a, b)
        assert L % h == 0
        out.append((p, h))
    return out, bits

def dlog(g, y, p, h, fac):                      # Pohlig-Hellman, g of order h
    x, M = 0, 1
    for ell, e in fac.items():
        q = ell**e
        gq, yq = pow(g, h // q, p), pow(y, h // q, p)
        gamma = pow(gq, q // ell, p); tab = {}; t = 1
        for d in range(ell): tab[t] = d; t = t * gamma % p
        xq = 0
        for k in range(e):
            c = pow(yq * pow(gq, -xq, p) % p, q // ell**(k + 1), p); xq += tab[c] * ell**k
        x = x + M * ((xq - x) * pow(M, -1, q) % q); M *= q
    return x % h

def char(p, h):
    """(a,b) with 2 = g^a, 3 = g^b for a generator g of <2,3> mod p.  Stripes of p: a*k + b*l mod h."""
    fac = factorint(h)
    for i in range(80):
        for j in range(80):
            g = pow(2, i, p) * pow(3, j, p) % p
            if pow(g, h, p) == 1 and all(pow(g, h // q, p) != 1 for q in fac):
                a, b = dlog(g, 2, p, h, fac), dlog(g, 3, p, h, fac)
                assert pow(g, a, p) == 2 % p and pow(g, b, p) == 3 % p
                return a, b
    raise RuntimeError(p)

class Lat:                                      # sublattice of Z^2, rows (A,B),(0,D); starts as n*Z^2
    def __init__(s, n): s.A, s.B, s.D = n, 0, n
    def add(s, x, y):
        A, B = s.A, s.B
        while x:
            q = A // x; A, B, x, y = x, y, A - q * x, B - q * y
        s.A, s.B = abs(A), (B if A > 0 else -B); s.D = math.gcd(s.D, y); s.B %= s.D
    def has(s, x, y):
        return x % s.A == 0 and (y - (x // s.A) * s.B) % s.D == 0

def bound(F, head_primes):
    head = [f for hp in head_primes for f in F if f[0] == hp]
    tail = [f for f in F if f[0] not in head_primes]
    LS = 1
    for f in head: LS = LS * f[1] // math.gcd(LS, f[1])
    k = np.arange(LS, dtype=np.int64)[:, None]; l = np.arange(LS, dtype=np.int64)[None, :]
    chi = [(a * k + b * l) % h for (p, h, a, b) in head]
    S = Lat(LS)                                 # dual group of the head's period lattice M
    for (p, h, a, b) in head: S.add((LS // h) * a, (LS // h) * b)
    types = {}
    for (p, h, a, b) in tail:
        g = max(d for d in divisors(math.gcd(h, LS)) if S.has((LS // d) * a, (LS // d) * b))
        key = min(((u * a) % g, (u * b) % g) for u in range(1, g + 1) if math.gcd(u, g) == 1) if g > 1 else (0, 0)
        types[(g,) + key] = types.get((g,) + key, 0.0) + 1.0 / h
    tk = list(types)
    maps = [((t[1] * k + t[2] * l) % t[0]).ravel() if t[0] > 1 else None for t in tk]
    size = [np.bincount(m, minlength=t[0]).astype(float) if m is not None else None for t, m in zip(tk, maps)]
    d01 = math.gcd(math.gcd(head[0][2] * head[1][3] - head[1][2] * head[0][3], head[0][1]), head[1][1])
    fix = 2 if d01 == 1 else 1                  # translation symmetry
    worst = (9.0, None)
    for rho in itertools.product(*([range(1)] * fix + [range(f[1]) for f in head[fix:]])):
        unc = np.ones((LS, LS), dtype=bool)
        for c, r in zip(chi, rho): unc &= (c != r)
        U = unc.mean(); uf = unc.ravel().astype(float); loss = 0.0
        for t, m, sz in zip(tk, maps, size):
            loss += types[t] * (U if m is None else (np.bincount(m, weights=uf, minlength=t[0]) / sz).max())
        if U - loss < worst[0]: worst = (U - loss, rho, U, loss)
    return worst

def selftest():
    # L = 12: primes 5,7,13.  Compare exact best coverage (brute force over all residues) with the bounds.
    F = [(p, h) + char(p, h) for p, h in census(12, B=1000)[0]]
    assert [f[0] for f in F] == [5, 7, 13], F
    k = np.arange(12)[:, None]; l = np.arange(12)[None, :]
    best = max(np.mean(np.logical_or.reduce([(a * k + b * l) % h == r for (p, h, a, b), r in zip(F, rs)]))
               for rs in itertools.product(*[range(f[1]) for f in F]))
    lb = bound(F, [5, 7])[0]
    print('L=12: exact best coverage = %.4f, so exact uncovered = %.4f; rigorous lower bound = %.4f' % (best, 1 - best, lb))
    assert lb <= 1 - best + 1e-12
    print('selftest ok')

if __name__ == '__main__':
    if sys.argv[1] == 'selftest': selftest(); sys.exit()
    L = int(sys.argv[1]); head = [int(x) for x in sys.argv[2].split(',')] if len(sys.argv) > 2 else [5, 7, 11, 13]
    C, bits = census(L)
    W = sum(Fraction(1, h) for p, h in C)
    print('L = %d: gcd(2^L-1, 3^L-1) has %d bits and exactly %d prime factors > 3;  W(L) = %.4f' % (L, bits, len(C), W))
    print('  smallest: ', C[:12])
    if W < 1: print('  W < 1: no covering with this period (union bound); uncovered >= %.4f' % (1 - W))
    F = [(p, h) + char(p, h) for p, h in C]
    v, rho, U, loss = bound(F, head)
    print('  head %s: uncovered fraction >= %.4f for every m   (head leaves %.4f, tail removes at most %.4f)' % (head, v, U, loss))
