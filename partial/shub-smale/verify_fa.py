"""Check the two-addition witnesses found by few_additions.py, and the growth of L_k."""
from sympy import primerange, n_order
from math import gcd, log2

cases = {30: (8, 1, 48, -24), 100: (264, -1, -78120, 118440),
         200: (23, -1, 243330805317600, -842316674799600)}
for k, (m, s, a, b) in cases.items():
    u = 2 ** m + s
    bad = []
    for p in primerange(3, k + 1):
        if u % p == 0:
            continue
        # v = 2^a u^b - 1 up to unit: check 2^a * u^b == 1 mod p
        if (pow(2, a, p) * pow(u, b, p)) % p != 1:
            bad.append(p)
    print(f"k={k}: primes <=k not dividing u*v: {bad or 'none'}")
for k in (300, 1000, 3000, 10000):
    L = 1
    for p in primerange(3, k + 1):
        o = n_order(2, p)
        L = L * o // gcd(L, o)
    print(f"k={k}: log2 L_k = {log2(L):.0f}  (= {log2(L)/k:.2f} k)")
