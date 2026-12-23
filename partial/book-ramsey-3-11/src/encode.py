"""CNF for one branch of order 28.

A red graph G on N=28 vertices is *feasible* if red edges have at most 2 common
red neighbours and blue pairs have at most 10 common blue neighbours.
For a blue pair uv: blue pages = 26 - d(u) - d(v) + c(u,v), so the condition is
c(u,v) <= d(u) + d(v) - 16.

Branch (D, H): vertex 0 has maximum red degree D, its red neighbourhood is
vertices 1..D and the red graph induced there is H (disjoint paths and cycles).

Soundness direction used for UNSAT: every feasible graph in the branch, suitably
relabelled, extends to a satisfying assignment.
"""
from itertools import combinations

N = 28
RED_CAP, BLUE_CAP = 2, 10
C0 = N - 2 - BLUE_CAP  # 16


def weight_f(d, n=N, red_cap=RED_CAP, blue_cap=BLUE_CAP):
    """sum_v weight_f(d(v)) = sum over ordered pairs of (codegree cap - codegree)."""
    c0 = n - 2 - blue_cap
    return -3 * d * d + (2 * n + c0 + red_cap - 1) * d - (n - 1) * c0


class CNF:
    def __init__(self):
        self.nv = 1
        self.cl = [[1]]  # variable 1 is TRUE

    def var(self):
        self.nv += 1
        return self.nv

    def add(self, *lits):
        if 1 in lits:
            return
        self.cl.append([l for l in lits if l != -1])

    def totalizer(self, lits, cap, both=False):
        """out[k-1] is forced true when at least k inputs are true (k <= cap).
        With both=True it is also forced false when fewer than k are true."""
        if len(lits) == 1:
            return lits[:]
        h = len(lits) // 2
        a = self.totalizer(lits[:h], cap, both)
        b = self.totalizer(lits[h:], cap, both)
        m = min(cap, len(a) + len(b))
        out = [self.var() for _ in range(m)]
        for i in range(len(a) + 1):
            for j in range(len(b) + 1):
                k = i + j
                if 1 <= k <= m:
                    self.add(*([-a[i - 1]] if i else []), *([-b[j - 1]] if j else []), out[k - 1])
                if both and k + 1 <= m:
                    self.add(*([a[i]] if i < len(a) else []), *([b[j]] if j < len(b) else []), -out[k])
        return out

    def lex_ge(self, xs, ys):
        """xs >= ys lexicographically."""
        pairs = [(x, y) for x, y in zip(xs, ys) if x != y]
        eq = 1
        for i, (x, y) in enumerate(pairs):
            self.add(-eq, x, -y)
            if i + 1 < len(pairs):
                nxt = self.var()
                # Given x >= y, the two are equal iff y is true or x is false.
                self.add(-eq, -y, nxt)
                self.add(-eq, x, nxt)
                eq = nxt

    def dimacs(self):
        out = [f"p cnf {self.nv} {len(self.cl)}"]
        out += [" ".join(map(str, c)) + " 0" for c in self.cl]
        return "\n".join(out) + "\n"


def h_components(comps):
    """comps: list of ('P'|'C', size). Returns (edges, generators) on labels 0..sum-1."""
    edges, gens, blocks, base = set(), [], [], 0
    for kind, k in comps:
        vs = list(range(base, base + k))
        base += k
        blocks.append((kind, k, vs))
        for a, b in zip(vs, vs[1:]):
            edges.add((a, b))
        if kind == "C":
            edges.add((vs[0], vs[-1]))
            gens.append({vs[i]: vs[(i + 1) % k] for i in range(k)})
            gens.append({vs[i]: vs[-i % k] for i in range(k)})
            for r in range(2, k):
                gens.append({vs[i]: vs[(r - i) % k] for i in range(k)})
        elif k > 1:
            gens.append({vs[i]: vs[k - 1 - i] for i in range(k)})
    for (k1, n1, v1), (k2, n2, v2) in combinations(blocks, 2):
        if (k1, n1) == (k2, n2):
            g = dict(zip(v1, v2))
            g.update(zip(v2, v1))
            gens.append(g)
    return edges, gens


def encode(D, comps, goodman=True, symmetry=True, n=N, red_cap=RED_CAP, blue_cap=BLUE_CAP):
    """n, red_cap, blue_cap differ from the defaults only in the validation tests."""
    N, C0 = n, n - 2 - blue_cap
    f = CNF()
    x = {}
    for u, v in combinations(range(N), 2):
        x[u, v] = x[v, u] = f.var()
    edges, gens = h_components(comps)
    S = list(range(1, D + 1))
    T = list(range(D + 1, N))
    assert sum(k for _, k in comps) == D
    for v in S:
        f.add(x[0, v])
    for v in T:
        f.add(-x[0, v])
    for i, j in combinations(range(D), 2):
        l = x[S[i], S[j]]
        f.add(l if (i, j) in edges else -l)

    # exact red degrees, unary; all at most D
    deg = []
    for v in range(N):
        o = f.totalizer([x[v, w] for w in range(N) if w != v], D + 1, both=True)
        deg.append(o)
        f.add(-o[D])
    ge = lambda v, k: 1 if k <= 0 else (-1 if k > D else deg[v][k - 1])

    for u, v in combinations(range(N), 2):
        cs = []
        for w in range(N):
            if w in (u, v):
                continue
            c = f.var()
            f.add(-x[u, w], -x[v, w], c)
            cs.append(c)
        cnt = f.totalizer(cs, D + 1)
        # red spine
        if len(cnt) > red_cap:
            f.add(-x[u, v], -cnt[red_cap])
        # blue spine: c <= d(u)+d(v)-16, i.e. c>=k implies d(u)+d(v) >= k+16
        for k in range(0, len(cnt) + 1):
            need = k + C0
            ck = [] if k == 0 else [-cnt[k - 1]]
            for i in range(0, D + 1):
                # d(u) <= i implies d(v) >= need - i
                f.add(x[u, v], *ck, ge(u, i + 1), ge(v, need - i))

    if goodman:
        # sum_v weight_f(d(v)) >= 0, written as sum of penalties <= budget
        wf = {d: weight_f(d, N, red_cap, blue_cap) for d in range(D + 1)}
        top = max(wf.values())
        unit = 2 if all((top - v) % 2 == 0 for v in wf.values()) else 1
        pen = {d: (top - wf[d]) // unit for d in wf}
        budget = N * top // unit

        def leaf(v):
            node = {}
            for d, p in pen.items():
                p = min(p, budget + 1)
                lit = node.setdefault(p, f.var())
                # d(v) == d implies penalty >= p
                f.add(-ge(v, d), ge(v, d + 1), lit)
            return node

        def merge(a, b):
            out = {}
            for i, li in list(a.items()) + [(0, 1)]:
                for j, lj in list(b.items()) + [(0, 1)]:
                    s = min(i + j, budget + 1)
                    if s:
                        lit = out.setdefault(s, f.var())
                        f.add(-li, -lj, lit)
            keys = sorted(out)
            for lo, hi in zip(keys, keys[1:]):
                f.add(-out[hi], out[lo])
            return out

        nodes = [leaf(v) for v in range(N)]
        while len(nodes) > 1:
            nodes = [merge(nodes[i], nodes[i + 1]) if i + 1 < len(nodes) else nodes[i]
                     for i in range(0, len(nodes), 2)]
        if budget + 1 in nodes[0]:
            f.add(-nodes[0][budget + 1])

    if symmetry:
        order = [(a, b) for a, b in combinations(range(N), 2)]
        perms = []
        for g in gens:
            perms.append({S[a]: S[b] for a, b in g.items()})
        for i in range(len(T)):
            for j in (i + 1, i + 2):
                if j < len(T):
                    perms.append({T[i]: T[j], T[j]: T[i]})
        for p in perms:
            a, b = [], []
            for u, v in order:
                pu, pv = p.get(u, u), p.get(v, v)
                if x[u, v] != x[pu, pv] and u != 0:
                    a.append(x[u, v])
                    b.append(x[pu, pv])
            f.lex_ge(a, b)
    return f, x
