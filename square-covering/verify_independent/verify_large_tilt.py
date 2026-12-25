#!/usr/bin/env python3
"""Independent check of (S) and (C') for tilt 0.06 <= theta <= pi/4, in exact rationals.

Written from the statements in the paper (papers/square-covering/paper.pdf) (Sections 1-2 and 4), not from verify_gadget.cpp.
No floating point is used anywhere in the accept/reject decisions.

Unit square Q: centre (X,Y), tilt theta, t = tan(theta/2), c = (1-t^2)/(1+t^2), s = 2t/(1+t^2).

(S)   T <= A_b + E_b,  T = lambda-mass of Q on the segments {j} x [0,1], all integers j.
(C')  T1 + T2 <= A_b/2 + E_b + A_l/2 + E_l  whenever T1, T2 > 0 and Q is not inside
      {x,y >= 0};  T1 = mass on {j} x [0,1], T2 = mass on [0,1] x {j}, j >= 0,
      density lambda^c on line 0 and lambda on the others.

Parameter space (t, X, Y):
  t in [61/2048, 849/2048], which contains [tan(0.03), tan(pi/8)];
  (S):  X in [0,1] (period 1 in X), Y in [-3/4, 3/2];
  (C'): X, Y in [-3/4, 3/2].
Outside these ranges T = 0, resp. T1*T2 = 0, since the half diagonal is < 0.7072 and the
segments carry mass only within distance 3/4 of the side.

Box test: centre (t0,X0,Y0), half widths (dt,dX,dY), rho >= sqrt(dX^2+dY^2) + dt.
Every square in the box lies between the squares Q- and Q+ with centre (X0,Y0), tilt
theta0 and sides 1-2rho, 1+2rho.  Left sides are evaluated on Q+, right sides on Q-.
"""
import sys, time
from math import isqrt
from multiprocessing import Pool

try:
    from flint import fmpq as Q
    BACKEND = "flint.fmpq"
    def floor_q(a): return int(a.p) // int(a.q)
except ImportError:
    from fractions import Fraction as Q
    BACKEND = "fractions.Fraction"
    def floor_q(a): return a.numerator // a.denominator

ZERO, ONE, HALF = Q(0), Q(1), Q(1, 2)
QUARTERS = [Q(k, 4) for k in range(5)]

def step(vals):
    return [(QUARTERS[k], QUARTERS[k + 1], Q(v, 100)) for k, v in enumerate(vals) if v]

LAM = step([53, 45, 28, 0])    # lambda
LAMC = step([41, 45, 28, 0])   # lambda^c
W = step([0, 50, 50, 26])      # w

def mass(f, lo, hi):
    """Integral of the step function f over (lo,hi)."""
    r = ZERO
    for a, b, v in f:
        l = lo if lo > a else a
        h = hi if hi < b else b
        if h > l:
            r += v * (h - l)
    return r

def mass_vertical(f, j, X, Y, h, c, s):
    """f-mass of the square (half side h) on {j} x [0,1]; f is a function of y."""
    d = j - X
    lo = max((-h - d * c) / s, (d * s - h) / c)
    hi = min((h - d * c) / s, (d * s + h) / c)
    return mass(f, Y + lo, Y + hi) if hi > lo else ZERO

def mass_horizontal(f, i, X, Y, h, c, s):
    """f-mass of the square on [0,1] x {i}; f is a function of x."""
    e = i - Y
    lo = max((-h - e * s) / c, (e * c - h) / s)
    hi = min((h - e * s) / c, (e * c + h) / s)
    return mass(f, X + lo, X + hi) if hi > lo else ZERO

def make_N(sigma, c, s):
    """N(z) = area of the square of side sigma below height z above its lowest vertex."""
    p, q = (s, c) if s <= c else (c, s)
    a, b, top = sigma * p, sigma * q, sigma * (c + s)
    total, tsc, half_a = sigma * sigma, 2 * s * c, a / 2
    def N(z):
        if z <= 0:
            return ZERO
        if z >= top:
            return total
        if z <= a:
            return z * z / tsc
        if z <= b:
            return sigma * (z - half_a) / q
        u = top - z
        return total - u * u / tsc
    return N

def areas(N, low):
    """(A, E): area of the square below 0, and integral of w over it, for lowest coordinate low."""
    A = N(-low)
    E = ZERO
    for a, b, v in W:
        E += v * (N(b - low) - N(a - low))
    return A, E

_rho_cache = {}
def sqrt_up(a):
    """A rational upper bound for sqrt(a), a >= 0."""
    r = _rho_cache.get(str(a))
    if r is None:
        n, d = (int(a.p), int(a.q)) if BACKEND == "flint.fmpq" else (a.numerator, a.denominator)
        k = 1 << 40
        r = Q(isqrt(n * d * k * k) + 1, d * k)
        assert r * r >= a
        _rho_cache[str(a)] = r
    return r

def accept(kind, t, X, Y, dt, dX, dY):
    den = 1 + t * t
    c, s = (1 - t * t) / den, 2 * t / den
    rho = sqrt_up(dX * dX + dY * dY) + dt
    hp, hm = HALF + rho, HALF - rho
    ext = hp * (c + s)                      # half width of the bounding box of Q+
    if hm > 0:
        N = make_N(2 * hm, c, s)
        low_y, low_x = Y - hm * (c + s), X - hm * (c + s)
    j0, j1 = -floor_q(ext - X), floor_q(X + ext)
    if kind == "S":
        T = ZERO
        for j in range(j0, j1 + 1):
            T += mass_vertical(LAM, j, X, Y, hp, c, s)
        if T == 0:
            return True
        if hm <= 0:
            return False
        A, E = areas(N, low_y)
        return T <= A + E
    # kind == "C"
    if X - ext >= 0 and Y - ext >= 0:
        return True
    T1 = ZERO
    for j in range(max(j0, 0), j1 + 1):
        T1 += mass_vertical(LAMC if j == 0 else LAM, j, X, Y, hp, c, s)
    if T1 == 0:
        return True
    i0, i1 = -floor_q(ext - Y), floor_q(Y + ext)
    T2 = ZERO
    for i in range(max(i0, 0), i1 + 1):
        T2 += mass_horizontal(LAMC if i == 0 else LAM, i, X, Y, hp, c, s)
    if T2 == 0:
        return True
    if hm <= 0:
        return False
    Ab, Eb = areas(N, low_y)
    Al, El = areas(N, low_x)
    return T1 + T2 <= Ab / 2 + Eb + Al / 2 + El

T_LO, T_CELLS, T_HALF = 61, 394, Q(1, 2048)
MAX_DEPTH = 40

def cells(kind):
    xs = (ZERO, Q(1, 32), 16) if kind == "S" else (Q(-3, 4), Q(1, 32), 36)
    ys = (Q(-3, 4), Q(1, 32), 36)
    return xs, ys

def run_slice(args):
    """All start boxes with a given t index."""
    kind, it = args
    (x0, hx, nx), (y0, hy, ny) = cells(kind)
    t = Q(T_LO + 2 * it + 1, 2048)
    stack = [(t, x0 + (2 * i + 1) * hx, y0 + (2 * j + 1) * hy, T_HALF, hx, hy, 0)
             for i in range(nx) for j in range(ny)]
    examined = accepted = depth = 0
    failures = []
    volume = ZERO                  # total volume of accepted leaves
    while stack:
        t, X, Y, dt, dX, dY, d = stack.pop()
        examined += 1
        depth = max(depth, d)
        if accept(kind, t, X, Y, dt, dX, dY):
            accepted += 1
            volume += 8 * dt * dX * dY
            continue
        if d >= MAX_DEPTH:
            failures.append((str(t), str(X), str(Y), str(dt), str(dX), str(dY)))
            if len(failures) > 5:
                break
            continue
        if dt >= dX and dt >= dY:
            h = dt / 2
            stack.append((t - h, X, Y, h, dX, dY, d + 1))
            stack.append((t + h, X, Y, h, dX, dY, d + 1))
        elif dX >= dY:
            h = dX / 2
            stack.append((t, X - h, Y, dt, h, dY, d + 1))
            stack.append((t, X + h, Y, dt, h, dY, d + 1))
        else:
            h = dY / 2
            stack.append((t, X, Y - h, dt, dX, h, d + 1))
            stack.append((t, X, Y + h, dt, dX, h, d + 1))
    region = (2 * T_HALF) * (2 * hx * nx) * (2 * hy * ny)
    return examined, accepted, depth, failures, volume == region

def verify(kind, pool):
    start = time.time()
    ex = ac = dp = 0
    fails, covered = [], True
    for n, (e, a, d, f, cov) in enumerate(
            pool.imap_unordered(run_slice, [(kind, i) for i in range(T_CELLS)], chunksize=1), 1):
        ex += e; ac += a; dp = max(dp, d); fails += f; covered &= cov
        if n % 50 == 0:
            print(f"  ({kind}) {n}/{T_CELLS} t-slices, {ex} boxes", flush=True)
    ok = not fails and covered
    print(f"({kind}) {'VERIFIED' if ok else 'FAILED'}: examined {ex}, accepted leaves {ac}, "
          f"max depth {dp}, leaf volume equals region volume: {covered}, "
          f"{time.time() - start:.0f} s", flush=True)
    for f in fails[:20]:
        print("  FAIL", f)
    return ok

if __name__ == "__main__":
    procs = int(sys.argv[1]) if len(sys.argv) > 1 else 10
    assert Q(T_LO + 2 * T_CELLS, 2048) == Q(849, 2048)
    print(f"arithmetic: {BACKEND}, {procs} processes")
    with Pool(procs) as pool:
        results = [verify(k, pool) for k in ("C", "S")]
    print("ALL VERIFIED" if all(results) else "NOT VERIFIED")
    sys.exit(0 if all(results) else 1)
