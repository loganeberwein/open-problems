"""Generate the certificates for `NoTwelve` in Hypergraph5/NT/Data.

For each of the 17 cases: write the CNF of `Hypergraph5/NT/Enc.lean`, refute it with cadical,
trim the proof with drat-trim to LRAT, and cut it into pieces that the Lean kernel checks.

    python scripts/nt_gen.py            all cases
    python scripts/nt_gen.py 5 9        only these cases

The environment variable DRAT_TRIM names the drat-trim executable
(https://github.com/marijnheule/drat-trim).
"""
import itertools as it
import json
import os
import subprocess
import sys
import tempfile
import time
from array import array
from collections import Counter

import psutil

sys.set_int_max_str_digits(0)

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CAD = os.environ.get('CADICAL') or os.path.expanduser(
    '~/.elan/toolchains/leanprover--lean4---v4.37.1/bin/cadical') + ('.exe' if os.name == 'nt' else '')
TRIM = os.environ.get('DRAT_TRIM', 'drat-trim')

TYPES = [(3, 3, 3, 3), (3, 3, 3, 2), (3, 3, 2, 2), (3, 2, 2, 2), (3, 2, 2, 1), (3, 2, 1, 1),
         (3, 1, 1, 1), (3, 1, 1, 0), (2, 2, 2, 2), (2, 2, 2, 1), (2, 2, 2, 0), (2, 2, 1, 1),
         (2, 2, 1, 0), (2, 1, 1, 1), (2, 1, 1, 0), (1, 1, 1, 1), (1, 1, 1, 0)]
# cases that use the sets of four in the reducibility clauses; the others need only three.
# Without them the cases below are satisfiable, except 9, whose proof is then over 50 MB.
FOUR = {5, 6, 7, 9, 11, 13, 14, 15, 16}


def canon(cs, v, p):
    a, b, c, t = TYPES[cs]
    sizes = [t, a - t, b - t, c - t, 4 + t - a - b, 4 + t - a - c, 4 + t - b - c]
    member = [(0, 1, 2, 4), (0, 1, 3, 5), (0, 2, 3, 6)][v]
    start = 0
    for r, s in enumerate(sizes):
        if start <= p < start + s:
            return r in member
        start += s
    return False


def var(ty, m, i, k=0):
    return ty + 16 * (m + 4096 * (i + 256 * k))


def pos(v):
    return 2 * v


def neg(v):
    return 2 * v + 1


def bits(m):
    return [v for v in range(12) if m >> v & 1]


def base(f, m):
    if f == 0:
        return [var(0, m, p) for p in range(19)]
    if f == 1:
        return [var(0, v, m) for v in range(12)]
    if f == 2:
        return [var(1, m, p) for p in range(19)]
    if f == 3:
        return [var(2, m, p) for p in range(19)]
    return [var(4, m, w) for w in range(12) if not m >> w & 1]


def ln(cs, c):
    if c < 16:
        return 19 if 3 <= c < 11 else 0
    p = c - 16
    return 12 if p < 18 and all(canon(cs, v, p) == canon(cs, v, p + 1) for v in range(3)) else 0


def vu(c, i):
    return var(0, c, i) if c < 16 else var(0, i, c - 16)


def vv(c, i):
    return var(0, c + 1, i) if c < 16 else var(0, i, c - 15)


def need(k, tot):
    return max(max(84 * k + 16 - 15 * tot, 0) // 17, 1)


def perm(j, a, b, c):
    return [(a, b, c), (a, c, b), (b, a, c), (b, c, a), (c, a, b), (c, b, a)][j]


def not_size(m, s):
    return [neg(var(10, m, 18, s - 1))] + ([pos(var(10, m, 18, s))] if s < 3 else [])


def gen(cs, kind, m, i, k):
    """the mirror of `NT.genOf`; only called where the guard holds"""
    if kind == 0:
        return [neg(var(1, m, i)), pos(var(0, k, i))]
    if kind == 1:
        return [pos(var(1, m, i))] + [neg(var(0, v, i)) for v in bits(m)]
    if kind == 2:
        return [neg(var(0, k, i)), pos(var(2, m, i))]
    if kind == 3:
        return [neg(var(2, m, i))] + [pos(var(0, v, i)) for v in bits(m)]
    if kind == 4:
        return [neg(var(3, m, i, k)), pos(var(0, i, k))]
    if kind == 5:
        return [neg(var(3, m, i, k)), neg(var(2, m, k))]
    if kind == 6:
        return [pos(var(3, m, i, k)), neg(var(0, i, k)), pos(var(2, m, k))]
    if kind == 7:
        return [pos(var(4, m, i))] + [pos(var(3, m, i, p)) for p in range(19)]
    if 8 <= kind <= 11:
        f, n = m % 8, m // 8
        s = lambda i, k: var(8 + f, n, i, k)
        if kind == 8:
            return [neg(s(i - 1, k)), pos(s(i, k))]
        lit = base(f, n)[i]
        if kind == 9:
            return [neg(lit), pos(s(i, k))] + ([] if k == 0 else [neg(s(i - 1, k - 1))])
        if kind == 10:
            return [neg(s(i, k)), pos(lit)] + ([] if i == 0 else [pos(s(i - 1, k))])
        return [neg(s(i, k))] + ([] if i == 0 else [pos(s(i - 1, k - 1)), pos(s(i - 1, k))])
    if kind == 12:
        return [pos(var(8, m, 18, 3))]
    if kind == 13:
        return [neg(var(8, m, 18, 4))]
    if kind == 14:
        return [neg(var(9, m, 11, 5))]
    if kind == 15:
        return [pos(var(1, m, p)) for p in range(19)]
    if kind == 16:
        return [neg(var(10, m, 18, 3))]
    if kind == 17:
        n = len(bits(m))
        return (([] if i == 0 else [neg(var(12, m, 12 - n - 1, i - 1))])
                + [neg(var(11, m, 18, need(n, n + i) - 1))])
    if kind == 18:
        a, b, c = bits(m)
        s = perm(k, *TYPES[i][:3])
        t = TYPES[i][3]
        return (not_size(2 ** a + 2 ** b, s[0]) + not_size(2 ** a + 2 ** c, s[1])
                + not_size(2 ** b + 2 ** c, s[2])
                + ([] if t == 0 else [neg(var(10, m, 18, t - 1))]) + [pos(var(10, m, 18, t))])
    if kind == 19:
        return [pos(var(0, m, i)) if canon(cs, m, i) else neg(var(0, m, i))]
    if kind == 20:
        return [pos(var(5, m, 0))]
    u, v = vu(m, i), vv(m, i)
    if kind == 21:
        return [neg(var(5, m, i)), pos(u), neg(v)]
    if kind == 22:
        return [neg(var(5, m, i)), neg(u), neg(v), pos(var(5, m, i + 1))]
    return [neg(var(5, m, i)), pos(u), pos(v), pos(var(5, m, i + 1))]


def tags(cs):
    K = 4 if cs in FOUR else 3

    def counter(f, m, kmax):
        for i in range(len(base(f, m))):
            for k in range(min(kmax, i + 1)):
                if i >= 1:
                    yield 8, f + 8 * m, i, k
                for kind in (9, 10) + ((11,) if k >= 1 else ()):
                    if not (kind == 9 and k and not i):
                        yield kind, f + 8 * m, i, k

    for v in range(12):
        yield from counter(0, v, 5)
        yield 12, v, 0, 0
        yield 13, v, 0, 0
    for p in range(19):
        yield from counter(1, p, 6)
        yield 14, p, 0, 0
    subsets = [(sum(1 << v for v in S), len(S))
               for n in range(2, max(K, 3) + 1) for S in it.combinations(range(12), n)]
    for m, n in subsets:
        if n == 2 or (n == 3 and cs > 0):
            for p in range(19):
                for k in bits(m):
                    yield 0, m, p, k
                yield 1, m, p, 0
            yield from counter(2, m, 4)
        if n == 2:
            yield 15, m, 0, 0
            yield 16, m, 0, 0
        if n <= K:
            for p in range(19):
                for k in bits(m):
                    yield 2, m, p, k
                yield 3, m, p, 0
            yield from counter(3, m, min(19, 4 * n))
            for w in range(12):
                if not m >> w & 1:
                    for p in range(19):
                        for kind in (4, 5, 6):
                            yield kind, m, w, p
                    yield 7, m, w, 0
            yield from counter(4, m, 12 - n)
            for i in range(12 - n + 1):
                if need(n, n + i) <= 19:
                    yield 17, m, i, 0
        if n == 3:
            for j in range(cs):
                for k in range(6):
                    yield 18, m, j, k
    for v in range(3):
        for p in range(19):
            yield 19, v, p, 0
    for c in range(34):
        if ln(cs, c):
            yield 20, c, 0, 0
            for i in range(ln(cs, c)):
                for kind in (21, 22, 23):
                    yield kind, c, i, 0


def tag_number(t):
    kind, m, i, k = t
    return kind + 32 * (m + 32768 * (i + 256 * k))


# A case whose proof exceeds 50 MB is split by whether a point lies in the fourth set of the
# clique (the variable `var(0, 3, p)`), and each half again until every proof is small enough.
# A sub-case is named by a word in `a` (in the set) and `b` (not in it): letter `j` is about the
# point `POINTS[j]`.  Each letter adds that unit clause to the starting clauses.
POINTS = [5, 10, 0, 15, 3, 8, 12, 17, 1, 6]
LIMIT_MB = 50
SPLITS = os.path.join(ROOT, 'scripts', 'nt_splits.json')


def words(d):
    return [''.join(w) for w in it.product('ab', repeat=d)]


def splits():
    """the sub-cases of each split case"""
    if os.path.exists(SPLITS):
        with open(SPLITS) as f:
            return {int(k): v for k, v in json.load(f).items()}
    return {5: words(1), 6: words(1), 7: words(1), 9: words(1), 11: words(2), 12: words(1),
            13: words(2), 14: words(3), 15: words(2), 16: words(4)}


def cube_of(word):
    return tuple((pos if c == 'a' else neg)(var(0, 3, POINTS[j])) for j, c in enumerate(word))


def jobs():
    sp = splits()
    return [(cs, w, cube_of(w)) for cs in range(len(TYPES)) for w in sp.get(cs, [''])]


def untag(n):
    kind, n = n % 32, n // 32
    m, n = n % 32768, n // 32768
    return kind, m, n % 256, n // 256


class Tags:
    """the starting tags, eight bytes each"""
    def __init__(self, cs):
        self.a = array('q', map(tag_number, tags(cs)))

    def __len__(self):
        return len(self.a)

    def __getitem__(self, i):
        return untag(self.a[i])


class Clauses:
    """the starting clauses, rebuilt from their tags when asked for, never held"""
    def __init__(self, cs, T, cube):
        self.cs, self.T, self.cube = cs, T, [array('i', [l]) for l in cube]

    def __len__(self):
        return len(self.T) + len(self.cube)

    def __getitem__(self, i):
        if i < len(self.T):
            return array('i', gen(self.cs, *self.T[i]))
        return self.cube[i - len(self.T)]

    def __iter__(self):
        return (self[i] for i in range(len(self)))


def solve(cs, tmp, cube=()):
    """Returns None if the trimmed proof is over the limit."""
    T = Tags(cs)
    C = Clauses(cs, T, cube)
    old = sorted({l // 2 for c in C for l in c})
    dense = {v: n + 1 for n, v in enumerate(old)}
    cnf, drat, lrat = (os.path.join(tmp, 'f.' + e) for e in ('cnf', 'drat', 'lrat'))
    with open(cnf, 'w') as f:
        f.write('p cnf %d %d\n' % (len(old), len(C)))
        for c in C:
            f.write(' '.join(str(-dense[l // 2] if l & 1 else dense[l // 2]) for l in c) + ' 0\n')
    del dense
    r = subprocess.run([CAD, '-q', '-n', '--no-binary', cnf, drat], capture_output=True)
    assert r.returncode != 10, 'case %d: SATISFIABLE' % cs
    assert r.returncode == 20, 'case %d: cadical failed: %d' % (cs, r.returncode)
    r = subprocess.run([TRIM, cnf, drat, '-L', lrat, '-t', '100000'], capture_output=True, text=True)
    assert 's VERIFIED' in r.stdout, r.stdout[-500:]
    size = os.path.getsize(lrat)
    if size > LIMIT_MB * 1e6:
        print('lrat MB %.1f exceeds the limit' % (size / 1e6), flush=True)
        return None
    # the starting clauses of a sub-case are treated as already derived
    added = {len(T) + 1 + j: (array('i', [l]), array('i')) for j, l in enumerate(cube)}
    empty = None
    with open(lrat) as f:
        for line in f:
            a = line.split()
            if a[1] == 'd':
                continue
            i = int(a[0])
            z = a.index('0', 1)
            lits = [int(x) for x in a[1:z]]
            hints = [int(x) for x in a[z + 1:-1]]
            assert all(h > 0 for h in hints)
            added[i] = (array('i', [2 * old[abs(x) - 1] + (x < 0) for x in lits]), array('i', hints))
            if not lits:
                empty = i
                break
    first = set(range(len(T) + 1, len(C) + 1))
    used, stack = {empty}, [empty]
    while stack:
        for h in added[stack.pop()][1]:
            if h in added and h not in used:
                used.add(h)
                stack.append(h)
    return T, C, added, sorted(used - first), size


def pack(words):
    assert all(w < 131072 for w in words)
    return sum(w << (17 * t) for t, w in enumerate(words))


def added_first(T, added):
    """the starting clauses of a sub-case"""
    return [i for i in added if len(T) < i and not added[i][1]]


def pieces(T, C, added, used, limit):
    """Cut the proof into pieces of about `limit` hints and handed-over clauses."""
    last_use = {}
    for i in used:
        for h in added[i][1]:
            if h in added:
                last_use[h] = i
    at, live = 0, [len(T) + 1 + j for j in range(len(added_first(T, added)))
                   if len(T) + 1 + j in last_use]
    while at < len(used):
        # the limit counts new steps only, and grows with the handed-over set, which is reloaded
        # by every piece
        end, cost, cap = at, 0, max(limit, len(live))
        while end < len(used) and (end == at or cost < cap):
            cost += len(added[used[end]][1]) + 1
            end += 1
        block = used[at:end]
        orig = sorted({h for i in block for h in added[i][1] if h not in added})
        ren = {o: n + 1 for n, o in enumerate(orig)}
        for n, i in enumerate(live + block):
            ren[i] = len(orig) + n + 1
        clauses = [C[o - 1] for o in orig] + [added[i][0] for i in live + block]
        freq = Counter(l // 2 for c in clauses for l in c)
        vars_ = [v for v, _ in freq.most_common()]
        nv = {v: n for n, v in enumerate(vars_)}
        new = lambda c: [2 * nv[l // 2] + l % 2 for l in c]
        packed = lambda c: pack([len(c)] + new(c))
        steps = []
        for i in block:
            lits, hints = added[i]
            steps.append(pack([len(lits), len(hints)] + new(lits) + [ren[h] for h in hints]))
        nxt = [i for i in live + block if i in last_use and last_use[i] > block[-1]]
        yield dict(
            last=end == len(used),
            dv=max(1, (len(vars_) - 1).bit_length()), d=max(ren.values()).bit_length(),
            vars=vars_, tags=[tag_number(T[o - 1]) for o in orig],
            ptags=[packed(C[o - 1]) for o in orig], pins=[packed(added[i][0]) for i in live],
            steps=steps, outs=[added[i][0] for i in nxt], ids=[ren[i] for i in nxt],
            pouts=[packed(added[i][0]) for i in nxt])
        live, at = nxt, end


def lean_list(name, ty, xs, show=str, per=200):
    def one(n, p):
        return 'def %s : List %s :=\n  [%s]\n' % (n, ty, ',\n   '.join(map(show, p)))
    if len(xs) <= per:
        return one(name, xs)
    parts = [xs[i:i + per] for i in range(0, len(xs), per)]
    out = ''.join(one('%s_%d' % (name, i), p) for i, p in enumerate(parts))
    return out + 'def %s : List %s :=\n  List.flatten [%s]\n' % (
        name, ty, ', '.join('%s_%d' % (name, i) for i in range(len(parts))))


LIMIT = 12000
PER_FILE = 4
CHAINS = 2


def write(name, body):
    path = os.path.join(ROOT, 'Hypergraph5', 'NT', 'Data', name + '.lean')
    if os.path.exists(path) and open(path, encoding='utf-8', newline='').read() == body:
        return
    os.makedirs(os.path.dirname(path), exist_ok=True)
    with open(path, 'w', encoding='utf-8', newline='\n') as f:
        f.write(body)


def emit(cs, name, cube, ps, imp):
    """Write the files of the (sub-)case `name`, which import `imp`."""
    mod = 'Hypergraph5.NT.Data.' + name

    def head(imp):
        return ('import %s\n\n/-! Generated by `scripts/nt_gen.py`. -/\n\n'
                'set_option maxRecDepth 100000\n\nnoncomputable section\n\nnamespace NT.%s\n\nopen TH\n\n' % (imp, name))

    body, part = [head(imp), lean_list('L0', '(List ℕ)', [[l] for l in cube],
                                       lambda c: '[%s]' % ','.join(map(str, c)))], 0
    show = lambda c: '[%s]' % ','.join(map(str, c))
    count, nvars, handed = 0, 0, 0
    for n, p in enumerate(ps):
        count, nvars, handed = n + 1, max(nvars, len(p['vars'])), max(handed, len(p['outs']))
        if n and n % PER_FILE == 0:
            body.append('end NT.%s\n' % name)
            write('%s_p%d' % (name, part), ''.join(body))
            body = [head('%s_p%d' % (mod, part))]
            part += 1
        for key in ('vars', 'tags', 'ptags', 'pins', 'steps'):
            body.append(lean_list('%s%d' % (key, n), 'ℕ', p[key]))
        args = '%d %d %d vars%d tags%d ptags%d L%d pins%d steps%d' % (cs, p['dv'], p['d'], n, n, n, n, n, n)
        if not p['last']:
            body.append(lean_list('L%d' % (n + 1), '(List ℕ)', p['outs'], show))
            body.append(lean_list('ids%d' % n, 'ℕ', p['ids']))
            body.append(lean_list('pouts%d' % n, 'ℕ', p['pouts']))
            body.append('theorem ok%d : mid %s L%d ids%d pouts%d = true := by\n  decide +kernel\n'
                        'theorem ne%d : L%d.all (fun c => !c.isEmpty) = true := by\n  decide +kernel\n\n'
                        % (n, args, n + 1, n, n, n, n + 1))
        else:
            body.append('theorem ok%d : last %s = true := by\n  decide +kernel\n\n' % (n, args))
    if cube:
        body.append('theorem unsat (M : Model %d) (h0 : ∀ c ∈ L0, SatL M.a c) : False :=\n' % cs)
    else:
        body.append('theorem unsat (M : Model %d) : False :=\n'
                    '  have h0 : ∀ c ∈ L0, SatL M.a c := fun _ h => absurd h List.not_mem_nil\n' % cs)
    for n in range(count - 1):
        body.append('  mid_false M ok%d ne%d h%d fun h%d =>\n' % (n, n, n, n + 1))
    body.append('  last_false M ok%d h%d\n\nend NT.%s\n' % (count - 1, count - 1, name))
    write(name, ''.join(body))
    return count, nvars, handed


def chain():
    """Once every sub-case is generated, make the files form `CHAINS` import chains, so that
    `lake build` checks at most that many at once."""
    J = jobs()
    for n, (cs, suffix, _) in enumerate(J):
        name = 'C%d%s' % (cs, suffix)
        first = os.path.join(ROOT, 'Hypergraph5', 'NT', 'Data', name + '_p0.lean')
        if not os.path.exists(first):
            first = os.path.join(ROOT, 'Hypergraph5', 'NT', 'Data', name + '.lean')
        with open(first, encoding='utf-8', newline='') as f:
            body = f.read()
        imp = 'Hypergraph5.NT.Run' if n < CHAINS else \
            'Hypergraph5.NT.Data.C%d%s' % J[n - CHAINS][:2]
        new = 'import %s\n' % imp + body[body.index('\n') + 1:]
        if new != body:
            with open(first, 'w', encoding='utf-8', newline='\n') as f:
                f.write(new)


def done(cs, suffix):
    return os.path.exists(os.path.join(ROOT, 'Hypergraph5', 'NT', 'Data',
                                       'C%d%s.lean' % (cs, suffix)))


def run(job):
    """Generate one sub-case. Exit status 0: written; 3: proof over the limit."""
    cs, suffix, cube = job
    name = 'C%d%s' % (cs, suffix)
    with tempfile.TemporaryDirectory(dir=os.environ.get('NT_TMP')) as tmp:
        res = solve(cs, tmp, cube)
    if res is None:
        return 3
    T, C, added, used, size = res
    count, nvars, handed = emit(cs, name, list(cube), pieces(T, C, added, used, LIMIT),
                                'Hypergraph5.NT.Run')
    print('case', name, 'clauses', len(C), 'lrat MB %.1f' % (size / 1e6), 'steps', len(used),
          'hints', sum(len(added[i][1]) for i in used), 'pieces', count,
          'vars', nvars, 'handed', handed, flush=True)
    return 0


def save(sp):
    with open(SPLITS + '.tmp', 'w') as out:
        json.dump(sp, out)
    os.replace(SPLITS + '.tmp', SPLITS)


def tree_mb(p):
    total = 0
    for q in [p] + p.children(recursive=True):
        try:
            total += q.memory_info().private if os.name == 'nt' else q.memory_info().rss
        except psutil.NoSuchProcess:
            pass
    return total / 2 ** 20


def kill(p):
    for q in p.children(recursive=True) + [p]:
        try:
            q.kill()
        except psutil.NoSuchProcess:
            pass


def schedule(wanted):
    """One process per sub-case. A sub-case that needs more than JOB_MB of memory, or whose proof
    is over LIMIT_MB, is split by a further point of the fourth set."""
    workers = int(os.environ.get('NT_WORKERS', '4'))
    job_mb = int(os.environ.get('NT_JOB_MB', '2048'))
    sp = splits()
    save(sp)
    queue = [(cs, w) for cs, w, _ in jobs() if cs in wanted and not done(cs, w)]
    running, failures, gave_up = {}, {}, []
    while queue or running:
        # start a job only while the machine has room for a whole one
        if queue and len(running) < workers and (
                not running or psutil.virtual_memory().available > (job_mb + 1024) * 2 ** 20):
            cs, w = queue.pop(0)
            proc = psutil.Popen([sys.executable, os.path.abspath(__file__), '--one', str(cs), w or '-'])
            running[cs, w] = proc
            time.sleep(5)
        time.sleep(1)
        for (cs, w), proc in list(running.items()):
            code = proc.poll()
            if code is None:
                try:
                    used = tree_mb(proc)
                except psutil.NoSuchProcess:
                    continue
                if used <= job_mb:
                    continue
                print('case C%d%s over %d MB of memory' % (cs, w, job_mb), flush=True)
                kill(proc)
                proc.wait()
                code = 3
            del running[cs, w]
            if code == 0:
                continue
            if code == 3 and len(w) < len(POINTS):
                leaves = sp.setdefault(cs, [''])
                i = leaves.index(w)
                leaves[i:i + 1] = [w + 'a', w + 'b']
                save(sp)
                queue += [(cs, w + 'a'), (cs, w + 'b')]
                print('case C%d%s split' % (cs, w), flush=True)
                continue
            failures[cs, w] = failures.get((cs, w), 0) + 1
            print('case C%d%s failed with status %s' % (cs, w, code), flush=True)
            if failures[cs, w] < 4:
                queue.append((cs, w))
            else:
                gave_up.append((cs, w))
    if not gave_up and all(done(*j[:2]) for j in jobs()):
        chain()
        print('ALL GENERATED', flush=True)
    else:
        print('INCOMPLETE', gave_up, flush=True)


if __name__ == '__main__':
    if sys.argv[1:2] == ['--one']:
        cs, w = int(sys.argv[2]), sys.argv[3].replace('-', '')
        sys.exit(run((cs, w, cube_of(w))))
    schedule([int(a) for a in sys.argv[1:]] or list(range(len(TYPES))))
