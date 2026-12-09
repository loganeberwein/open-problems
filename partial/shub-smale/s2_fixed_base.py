"""Two additive gates, fixed first base w: lattice
  Lambda_w = {(a,b): 2^a w^b = +-1 (mod p) for all odd primes p <= k, p not dividing w}.
Computes the shortest vector (Gauss reduction, l2; sup-norm reported), the second
minimum, the index, and log2 L'_k. Checks Lemma C (2*T1*T2 >= index) and reports growth
of log2(sup-norm of shortest vector) with k.
Also: minimum over w = 2^m +- 1, m <= MMAX (cost proxy log2 m + log2 sup).
Discrete logs via per-prime tables."""
import os
import sys
from math import gcd, log2
from multiprocessing import Pool

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from few_additions import kernel_mod, gauss  # reuse the lattice code


def primes_upto(n):
    s = bytearray([1]) * (n + 1)
    s[0:2] = b'\x00\x00'
    for i in range(2, int(n ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(3, n + 1) if s[i]]


def prim_root(p):
    phi = p - 1
    fs, n, f = [], phi, 2
    while f * f <= n:
        if n % f == 0:
            fs.append(f)
            while n % f == 0:
                n //= f
        f += 1
    if n > 1:
        fs.append(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in fs):
            return g


TABLE = {}


def table(p):
    if p not in TABLE:
        g = prim_root(p)
        lg = [0] * p
        x = 1
        for e in range(p - 1):
            lg[x] = e
            x = x * g % p
        TABLE[p] = lg
    return TABLE[p]


def lattice_for(w, ps):
    b1, b2 = (1, 0), (0, 1)
    ordL = 1
    for p in ps:
        if w % p == 0:
            continue
        lg = table(p)
        n = (p - 1) // 2          # work modulo +-1
        c1, c2 = lg[2] % n, lg[w % p] % n
        o2 = n // gcd(c1, n)      # order of 2 in (Z/p)^*/{+-1}
        ordL = ordL * o2 // gcd(ordL, o2)
        if n == 1:
            continue
        w1 = (c1 * b1[0] + c2 * b1[1]) % n
        w2 = (c1 * b2[0] + c2 * b2[1]) % n
        if w1 == 0 and w2 == 0:
            continue
        K = kernel_mod(w1, w2, n)
        nb = [(k0 * b1[0] + k1 * b2[0], k0 * b1[1] + k1 * b2[1]) for k0, k1 in K]
        b1, b2 = gauss(nb[0], nb[1])
    index = abs(b1[0] * b2[1] - b1[1] * b2[0])
    return b1, b2, index, ordL


def sup(v):
    return max(abs(v[0]), abs(v[1]), 1)


def job(args):
    k, ws, mmax = args
    ps = primes_upto(k)
    out = []
    for w in ws:
        b1, b2, idx, ordL = lattice_for(w, ps)
        T1, T2 = sup(b1), sup(b2)
        out.append((w, log2(T1), log2(T2), log2(idx), log2(ordL), 2 * T1 * T2 >= idx))
    best = None
    for m in range(1, mmax + 1):
        for sg in (-1, 1):
            w = 2 ** m + sg
            if w <= 1:
                continue
            b1, b2, idx, _ = lattice_for(w, ps)
            c = log2(m) + log2(sup(b1))
            if best is None or c < best[0]:
                best = (c, m, sg, b1)
    return k, out, best


if __name__ == "__main__":
    ks = [int(x) for x in sys.argv[1].split(',')]
    mmax = int(sys.argv[2])
    ws = [3, 5, 7, 9, 17, 31, 33, 257]
    with Pool(2) as pool:
        for k, out, best in pool.imap(job, [(k, ws, mmax) for k in ks]):
            print(f"\nk={k}", flush=True)
            for w, l1, l2, li, lo, okC in out:
                print(f"  w={w:4d}: log2|v1|={l1:8.1f} log2|v2|={l2:8.1f} log2 index={li:8.1f} "
                      f"log2 ord(2)={lo:8.1f} 2T1T2>=index:{okC}")
            print(f"  best over w=2^m+-1, m<={mmax}: cost~{best[0]:.1f} (m={best[1]}, sign={best[2]}, v={best[3]})",
                  flush=True)
