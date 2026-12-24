"""Generate the Lean certificates for TraceHitting: encode, solve with CaDiCaL, trim the LRAT
proof, and write one Lean file per size distribution. Usage: python th_gen.py [b n2 n3 n4]"""
import itertools, subprocess, sys, os, math, tempfile
ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
# the CaDiCaL shipped with the Lean toolchain, unless CADICAL names another one
CAD = os.environ.get('CADICAL') or os.path.expanduser(
    '~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/cadical' + ('.exe' if os.name == 'nt' else ''))

def dists():
    out = []
    for b in (12, 13, 14, 15):
        D = 5 * b - 56
        for n2 in range(D // 3 + 1):
            for n3 in range((D - 3 * n2) // 2 + 1):
                n4 = D - 3 * n2 - 2 * n3
                if n2 + n3 + n4 <= b and 6 * n2 + 6 * n3 + 4 * n4 <= 42:
                    out.append((b, n2, n3, n4))
    return out

class Enc:
    def __init__(self, b, n2, n3, n4):
        self.b, self.n2, self.n3, self.n4 = b, n2, n3, n4
        self.k = 4 if b == 12 else 5
    def sz(self, j):
        if j < self.n2: return 2
        if j < self.n2 + self.n3: return 3
        if j < self.n2 + self.n3 + self.n4: return 4
        return 5
    def cl(self, c):
        vx = lambda p, j: p * 15 + j
        if c < 15: return [vx(p, c) for p in range(14)] if c < self.b else []
        if c < 29: return [vx(c - 15, j) for j in range(self.b)]
        return [vx(c - 29, j) for j in range(self.b) for _ in range(5 - self.sz(j))]
    def clauses(self):
        """yield (kind, c, i, k, literals); literal = 2*var + neg"""
        P = lambda v: 2 * v
        N = lambda v: 2 * v + 1
        vx = lambda p, j: p * 15 + j
        vs = lambda c, i, k: 210 + (c * 24 + i) * 8 + k
        vy = lambda p, q, i: 8466 + (p * 14 + q) * 15 + i
        ve = lambda t, k: 11406 + t * 16 + k
        vz = lambda r, j: 11870 + r * 15 + j
        for c in range(43):
            L = self.cl(c)
            if not L: continue
            lo = self.sz(c) if c < 15 else 4 if c < 29 else 0
            hi = self.sz(c) if c < 15 else 4 if c < 29 else 3
            n = len(L)
            for i in range(n):
                for k in range(hi + 1):
                    if i >= 1: yield 0, c, i, k, [N(vs(c, i - 1, k)), P(vs(c, i, k))]
                    if k == 0 or i >= 1:
                        yield 1, c, i, k, [2 * L[i] + 1, P(vs(c, i, k))] + ([] if k == 0 else [N(vs(c, i - 1, k - 1))])
                    yield 2, c, i, k, [N(vs(c, i, k)), P(L[i])] + ([] if i == 0 else [P(vs(c, i - 1, k))])
                    if k >= 1:
                        yield 3, c, i, k, [N(vs(c, i, k))] + ([] if i == 0 else [P(vs(c, i - 1, k - 1)), P(vs(c, i - 1, k))])
            if lo >= 1: yield 4, c, 0, 0, [P(vs(c, n - 1, lo - 1))]
            yield 5, c, 0, 0, [N(vs(c, n - 1, hi))]
        for p, q in itertools.combinations(range(14), 2):
            for i in range(self.b):
                yield 6, p, q, i, [N(vy(p, q, i)), P(vx(p, i))]
                yield 7, p, q, i, [N(vy(p, q, i)), P(vx(q, i))]
            yield 8, p, q, 0, [P(vy(p, q, j)) for j in range(self.b)]
        for t in range(28):
            if t < 15:
                n = 14 if t + 1 < self.b and self.sz(t) == self.sz(t + 1) else 0
            else:
                n = self.b
            if not n: continue
            yield 9, t, 0, 0, [P(ve(t, 0))]
            for i in range(n):
                u = vx(i, t) if t < 15 else vx(t - 15, i)
                v = vx(i, t + 1) if t < 15 else vx(t - 14, i)
                yield 10, t, i, 0, [N(ve(t, i)), P(u), N(v)]
                yield 11, t, i, 0, [N(ve(t, i)), N(u), N(v), P(ve(t, i + 1))]
                yield 12, t, i, 0, [N(ve(t, i)), P(u), P(v), P(ve(t, i + 1))]
        for r in range(math.comb(14, self.k)):
            S = unrank(self.k, 14, r)
            for j in range(self.b):
                for m, p in enumerate(S):
                    yield 13, r, j, m, [N(vz(r, j)), N(vx(p, j))]
            yield 14, r, 0, 0, [P(vz(r, j)) for j in range(self.b)]

def unrank(k, c, r):
    out = []
    while k and c:
        h = math.comb(c - 1, k)
        if h <= r:
            out.append(c - 1); r -= h; k -= 1
        c -= 1
    return out

def solve(cls, tmp):
    cnf, lrat = os.path.join(tmp, 'f.cnf'), os.path.join(tmp, 'f.lrat')
    nv = max(l for c in cls for l in c[4]) // 2 + 1
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (nv, len(cls)))
        for c in cls:
            f.write(' '.join(str(-(l // 2 + 1) if l & 1 else l // 2 + 1) for l in c[4]) + ' 0\n')
    r = subprocess.run([CAD, '-q', '-n', cnf, lrat, '--lrat', '--no-binary'], capture_output=True)
    assert r.returncode == 20, 'not UNSAT: %d' % r.returncode
    added = {}
    for line in open(lrat):
        a = line.split()
        if a[1] == 'd': continue
        i = int(a[0]); z = a.index('0', 1)
        lits = [int(x) for x in a[1:z]]
        hints = [int(x) for x in a[z + 1:-1]]
        assert all(h > 0 for h in hints)
        added[i] = (lits, hints)
        if not lits: empty = i; break
    used, stack = {empty}, [empty]
    while stack:
        for h in added[stack.pop()][1]:
            if h in added and h not in used:
                used.add(h); stack.append(h)
    return added, sorted(used)

def code(l):
    return 2 * (abs(l) - 1) + (l < 0)

def pack(words):
    assert all(w < 131072 for w in words)
    return sum(w << (17 * t) for t, w in enumerate(words))

def pieces(cls, added, used, limit):
    """Cut the proof into pieces of about `limit` hints and handed-over clauses."""
    last_use = {}
    for i in used:
        for h in added[i][1]:
            if h in added: last_use[h] = i
    out, pos, live = [], 0, []
    while pos < len(used):
        end, cost = pos, len(live)
        while end < len(used) and (end == pos or cost < limit):
            cost += len(added[used[end]][1]) + 1
            end += 1
        block = used[pos:end]
        orig = sorted({h for i in block for h in added[i][1] if h not in added})
        ren = {o: n + 1 for n, o in enumerate(orig)}
        for n, i in enumerate(live + block):
            ren[i] = len(orig) + n + 1
        steps = []
        for i in block:
            lits, hints = added[i]
            steps.append(pack([len(lits), len(hints)] + [code(l) for l in lits] + [ren[h] for h in hints]))
        tags = [c[0] + 16 * c[1] + 65536 * c[2] + 268435456 * c[3] for c in (cls[o - 1] for o in orig)]
        nxt = [i for i in live + block if i in last_use and last_use[i] > block[-1]]
        depth = max(ren.values()).bit_length()
        entry = [pack([len(added[i][0])] + [code(l) for l in added[i][0]]) for i in nxt]
        out.append((depth, tags, steps, [ren[i] for i in nxt], entry))
        live, pos = nxt, end
    return out

def lean_list(name, xs, per=200):
    if len(xs) <= per:
        return 'def %s : List ℕ :=\n  [%s]\n' % (name, ',\n   '.join(map(str, xs)))
    parts = [xs[i:i + per] for i in range(0, len(xs), per)]
    out = ''.join('def %s_%d : List ℕ :=\n  [%s]\n' % (name, i, ',\n   '.join(map(str, p))) for i, p in enumerate(parts))
    out += 'def %s : List ℕ :=\n  List.flatten [%s]\n' % (name, ', '.join('%s_%d' % (name, i) for i in range(len(parts))))
    return out

LIMIT = 12000

def write(name, body):
    path = os.path.join(ROOT, 'Hypergraph5', 'TH', 'Data', name + '.lean')
    if os.path.exists(path) and open(path, encoding='utf-8', newline='').read() == body:
        return
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(body)

def emit(b, n2, n3, n4, imp='Hypergraph5.TH.Run'):
    e = Enc(b, n2, n3, n4)
    cls = list(e.clauses())
    with tempfile.TemporaryDirectory() as tmp:
        added, used = solve(cls, tmp)
    name = 'C%d_%d_%d_%d' % (b, n2, n3, n4)
    ps = pieces(cls, added, used, LIMIT)
    P = '⟨%d, %d, %d, %d, %d⟩' % (b, e.k, n2, n3, n4)
    base = 'Hypergraph5.TH.Data.' + name
    per = 20 if len(ps) > 80 else len(ps)
    def head(imp):
        return ('import %s\n\n/-! Generated by `scripts/th_gen.py`. -/\n\n'
                'set_option maxRecDepth 100000\n\nnamespace TH.%s\n\n' % (imp, name))
    body = [head(imp), 'def L0 : List ℕ := []\n']
    part = 0
    for n, (d, tags, steps, ids, outs) in enumerate(ps):
        if n and n % per == 0:
            body.append('end TH.%s\n' % name)
            write('%s_p%d' % (name, part), ''.join(body))
            body = [head('%s_p%d' % (base, part))]
            part += 1
        body.append(lean_list('tags%d' % n, tags))
        body.append(lean_list('steps%d' % n, steps))
        if n + 1 < len(ps):
            body.append(lean_list('ids%d' % n, ids))
            body.append(lean_list('L%d' % (n + 1), outs))
            body.append('theorem ok%d : mid %s %d tags%d L%d steps%d ids%d L%d = true := by\n  decide +kernel\n\n'
                        % (n, P, d, n, n, n, n, n + 1))
        else:
            body.append('theorem ok%d : last %s %d tags%d L%d steps%d = true := by\n  decide +kernel\n\n'
                        % (n, P, d, n, n, n))
    body.append('theorem unsat (M : Model %s) : False :=\n'
                '  have hlen := sum_defc (P := %s) M.b_le (by decide)\n'
                '  have h0 : ∀ e ∈ L0, Good M.a (entry e) := fun _ h => absurd h List.not_mem_nil\n' % (P, P))
    for n in range(len(ps) - 1):
        body.append('  mid_false M hlen ok%d h%d fun h%d =>\n' % (n, n, n + 1))
    body.append('  last_false M hlen ok%d h%d\n\nend TH.%s\n' % (len(ps) - 1, len(ps) - 1, name))
    body = ''.join(body)
    write(name, body)
    print(name, 'pieces', len(ps), 'live', max(len(p[4]) for p in ps), 'bytes', len(body), flush=True)
    return 'Hypergraph5.TH.Data.' + name

if __name__ == '__main__':
    if len(sys.argv) > 1:
        emit(*map(int, sys.argv[1:5]))
    else:
        # three import chains, so that at most three certificates are checked at once
        tails = ['Hypergraph5.TH.Run'] * 3
        big = (12, 0, 0, 4)
        for n, d in enumerate(dists()):
            if d != big:
                tails[n % 3] = emit(*d, imp=tails[n % 3])
        emit(*big, imp=tails[0])
