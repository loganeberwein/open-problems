"""Cutting-plane LP for the point certificates of k = 3, 4 (same format as cert_k5.json)."""
import json, sys
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix, vstack

# usage: python lp_small.py K cert_k5.json out.json
k = int(sys.argv[1]); out = sys.argv[3]
C = json.load(open(sys.argv[2])); S = C['samples']; m = 6; n = m * k
pts = [(x, y) for x in range(n + 1) for y in range(n + 1)]
def orbit(x, y):
    a, b = min(x, n - x), min(y, n - y)
    return (min(a, b), max(a, b))
orbs = sorted({orbit(*p) for p in pts}); oi = {o: i for i, o in enumerate(orbs)}
of = np.array([oi[orbit(*p)] for p in pts]); size = np.bincount(of)
X = np.array([p[0] for p in pts]); Y = np.array([p[1] for p in pts])

def windows(w, thresh, per_angle):
    """rows (point index sets) of windows of weight > thresh; also the largest weight seen"""
    found, worst = [], 0.0
    for p, q in S:
        c, d, N = q*q - p*p, 2*p*q, m*(q*q + p*p)
        U = c*X + d*Y; V = c*Y - d*X
        ov = np.argsort(V, kind='stable'); Vs = V[ov]; Us = U[ov]; ws = w[of[ov]]
        cand = []
        for u0 in np.unique(Us[ws > 0]):
            sel = (Us >= u0) & (Us < u0 + N)
            idx = ov[sel]; v = Vs[sel]; cs = np.concatenate([[0], np.cumsum(ws[sel])])
            hi = np.searchsorted(v, v + N)
            tot = cs[hi] - cs[:-1]
            j = int(np.argmax(tot))
            worst = max(worst, tot[j])
            if tot[j] > thresh:
                cand.append((tot[j], tuple(np.sort(idx[j:hi[j]]))))
        cand.sort(reverse=True)
        found += [c[1] for c in cand[:per_angle]]
    return found, worst

def row(s):
    return np.bincount(of[list(s)], minlength=len(orbs))

seen, rows = set(), []
w = np.ones(len(orbs)) * 0.5
for it in range(400):
    new, worst = windows(w, 1 + 1e-7, 40)
    tot = float(size @ w)
    for s in new:
        r = row(s)
        key = r.tobytes()
        if key not in seen:
            seen.add(key); rows.append(csr_matrix(r))
    print(it, 'rows', len(rows), 'total', round(tot, 4), 'worst', round(float(worst), 5), flush=True)
    if worst <= 1 + 1e-7 and rows:
        break
    A = vstack(rows).tocsr()
    res = linprog(-size, A_ub=A, b_ub=np.ones(A.shape[0]), bounds=(0, 1), method='highs')
    assert res.status == 0, res.message
    w = res.x
    print('   lp', -res.fun, flush=True)

W = 1000
wi = np.floor(w * W + 1e-6).astype(int)
_, worst = windows(wi.astype(float), 10**9, 1)
total = int(size @ wi)
print('integer total', total, 'max window', worst, 'need >', (k*k + 1) * W)
assert worst <= W and total > (k*k + 1) * W
points = [[x, y, int(wi[of[i]])] for i, (x, y) in enumerate(pts) if wi[of[i]] > 0]
assert sum(p[2] for p in points) == total
json.dump(dict(K=k, m=m, W=W, points=points, samples=S), open(out, 'w'))
