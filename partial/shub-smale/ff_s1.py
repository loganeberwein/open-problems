"""Fake world, one additive gate: in F_2[t], does P_d (product of all nonzero polys of
degree 1..d) divide t^x * (t^n + 1)^(2^(d+1)) with n = lcm(2^j - 1, j <= d)?
Check via t^(n*2^(d+1)) mod R where P_d = t^a * R, gcd(R, t) = 1.
Gate count: build t^n by square-and-multiply (<= 2 log2 n), one +1 gate, d+1 squarings
(Frobenius), t^x by <= 2 log2 x, one product."""
import sys
from math import gcd, log2


def mul(a, b):
    r = 0
    while b:
        if b & 1:
            r ^= a
        a <<= 1
        b >>= 1
    return r


def mod(a, m):
    dm = m.bit_length() - 1
    while a and a.bit_length() - 1 >= dm:
        a ^= m << (a.bit_length() - 1 - dm)
    return a


def powmod_t(e, m):
    r, base = 1, mod(0b10, m)
    while e:
        if e & 1:
            r = mod(mul(r, base), m)
        base = mod(mul(base, base), m)
        e >>= 1
    return r


def main(dmax):
    for d in range(1, dmax + 1):
        P = 1
        for f in range(2, 2 ** (d + 1)):
            P = mul(P, f)
        a = 0
        R = P
        while R & 1 == 0:
            R >>= 1
            a += 1
        n = 1
        for j in range(1, d + 1):
            n = n * (2 ** j - 1) // gcd(n, 2 ** j - 1)
        E = n * 2 ** (d + 1)
        ok = (powmod_t(E, R) == 1)
        gates = 2 * log2(n) + 1 + (d + 1) + 2 * log2(max(a, 2)) + 1
        print(f"d={d:2d} k~2^d={2**d:5d} log2 n={log2(n):6.1f} divides={ok} "
              f"gates<={gates:6.1f}  d^2={d*d}", flush=True)


if __name__ == "__main__":
    main(int(sys.argv[1]))
