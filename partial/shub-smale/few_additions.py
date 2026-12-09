"""Cost of building a multiple of k! with s = 1 or s = 2 addition/subtraction gates.
Model: start {1, 2} (de Melo-Svaiter / Zhang convention); gates +,-,x; s counts +/- gates.

s = 1: the only new base is u = 2^m +/- 1, so N = 2^x u^y. Every odd prime p <= k must
divide u, forcing ord_p(2) | m (or 2m). Dominant cost ~ log2 m, minimal m = L_k := lcm ord_p(2).

s = 2: second base v = 2^a u^b - 1 (or u^b - 2^|a|). Odd primes p <= k not dividing u must
divide v, i.e. a*log(2) + b*log(u) = 0 in Z/(p-1) for all such p (discrete logs).
The valid (a,b) form a lattice; its shortest vector gives the cheapest v.
Dominant cost proxy: log2 m + max(log2|a|, log2|b|) (2^a u^b by simultaneous exponentiation;
final exponents x,y,z cost only O(log k)).
The '+1' variant (coset, at most a factor 2 in exponents) is not searched.
"""
import sys
from math import gcd, log2
from multiprocessing import Pool
from sympy import primerange, n_order, primitive_root, discrete_log


def kernel_mod(w1, w2, n):
    """Basis of {y in Z^2 : w1*y1 + w2*y2 = 0 mod n}."""
    r = [w1 % n, w2 % n, n]
    U = [[1, 0, 0], [0, 1, 0], [0, 0, 1]]  # columns of U

    def colop(i, j, q):  # col_i -= q*col_j
        r[i] -= q * r[j]
        for t in range(3):
            U[t][i] -= q * U[t][j]

    while sum(1 for v in r if v != 0) > 1:
        nz = [i for i in range(3) if r[i] != 0]
        piv = min(nz, key=lambda i: abs(r[i]))
        for i in nz:
            if i != piv:
                colop(i, piv, r[i] // r[piv])
    zero_cols = [i for i in range(3) if r[i] == 0]
    return [(U[0][i], U[1][i]) for i in zero_cols]


def gauss(b1, b2):
    def n2(v): return v[0] * v[0] + v[1] * v[1]
    def dot(u, v): return u[0] * v[0] + u[1] * v[1]
    if n2(b1) > n2(b2):
        b1, b2 = b2, b1
    while True:
        num, den = dot(b1, b2), n2(b1)
        q = (2 * num + den) // (2 * den)  # exact rounding for big ints
        b2 = (b2[0] - q * b1[0], b2[1] - q * b1[1])
        if n2(b2) >= n2(b1):
            return b1, b2
        b1, b2 = b2, b1


def lattice_shortest(constraints):
    """constraints: list of (c1, c2, n) meaning c1*a + c2*b = 0 mod n."""
    b1, b2 = (1, 0), (0, 1)
    for c1, c2, n in constraints:
        w1 = (c1 * b1[0] + c2 * b1[1]) % n
        w2 = (c1 * b2[0] + c2 * b2[1]) % n
        if w1 == 0 and w2 == 0:
            continue
        K = kernel_mod(w1, w2, n)
        nb = [(k0 * b1[0] + k1 * b2[0], k0 * b1[1] + k1 * b2[1]) for k0, k1 in K]
        b1, b2 = gauss(nb[0], nb[1])
    return b1


def lg(x):
    x = abs(x)
    return log2(x) if x > 1 else 0.0


def prime_data(k):
    data = []
    for p in primerange(3, k + 1):
        g = primitive_root(p)
        data.append((p, g, discrete_log(p, 2, g)))
    return data


def analyse(k, mmax=400):
    data = prime_data(k)
    L = 1
    for p, _, _ in data:
        o = n_order(2, p)
        L = L * o // gcd(L, o)
    c1 = lg(L)
    best = (c1, None)
    for m in range(1, mmax + 1):
        for sgn in (-1, 1):
            if 2 ** m + sgn <= 1:
                continue  # u = 1 makes v = u^b - 1 = 0: degenerate
            cons = []
            for p, g, l2 in data:
                um = (pow(2, m, p) + sgn) % p
                if um == 0:
                    continue  # p already divides u
                lu = discrete_log(p, um, g)
                cons.append((l2, lu, p - 1))
            a, b = lattice_shortest(cons) if cons else (0, 0)
            cost = lg(m) + max(lg(a), lg(b))
            if cost < best[0]:
                best = (cost, (m, sgn, a, b))
    return k, c1, best


if __name__ == "__main__":
    ks = [int(x) for x in sys.argv[1:]]
    with Pool(2) as pool:
        for k, c1, (c2, arg) in pool.imap(analyse, ks):
            print(f"k={k:4d}  s=1 cost~log2(L_k)={c1:7.1f}   s=2 best cost~{c2:7.1f}  "
                  f"ratio={c2/c1 if c1 else 0:.2f}  args(m,sign,a,b)={arg}", flush=True)
