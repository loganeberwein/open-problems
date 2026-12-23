"""Sanity tests for verify_large_tilt.py (floating point is used only here, as a referee),
and negative controls showing that the box test can fail."""
import math, random
import verify_large_tilt as V

def inside(px, py, X, Y, h, c, s):
    u = (px - X) * c + (py - Y) * s
    v = -(px - X) * s + (py - Y) * c
    return abs(u) < h and abs(v) < h

def brute_mass(f, pts, ds):
    tot = 0.0
    for a, b, v in f:
        n = int(round((float(b) - float(a)) / ds))
        for k in range(n):
            y = float(a) + (k + .5) * ds
            if pts(y):
                tot += float(v) * ds
    return tot

random.seed(1)
worst_m = worst_a = 0.0
for _ in range(60):
    t = V.Q(random.randint(61, 848), 2048)
    X, Y = V.Q(random.randint(-48, 96), 64), V.Q(random.randint(-48, 96), 64)
    h = V.Q(random.randint(22, 36), 64)
    c, s = (1 - t * t) / (1 + t * t), 2 * t / (1 + t * t)
    fc, fs, fX, fY, fh = [float(V_) for V_ in ()] or [None] * 5
    conv = lambda q: int(q.p) / int(q.q) if V.BACKEND == "flint.fmpq" else float(q)
    fc, fs, fX, fY, fh = map(conv, (c, s, X, Y, h))
    f = [(conv(a), conv(b), conv(v)) for a, b, v in V.LAM]
    j = random.randint(-1, 2)
    exact = conv(V.mass_vertical(V.LAM, j, X, Y, h, c, s))
    approx = brute_mass(f, lambda y: inside(j, y, fX, fY, fh, fc, fs), 1e-4)
    worst_m = max(worst_m, abs(exact - approx))
    exact = conv(V.mass_horizontal(V.LAM, j, X, Y, h, c, s))
    approx = brute_mass(f, lambda x: inside(x, j, fX, fY, fh, fc, fs), 1e-4)
    worst_m = max(worst_m, abs(exact - approx))
    # areas against a midpoint grid in the square's own frame
    N = V.make_N(2 * h, c, s)
    A, E = V.areas(N, Y - h * (c + s))
    n = 300
    ga = ge = 0.0
    cell = (2 * fh / n) ** 2
    wf = [(conv(a), conv(b), conv(v)) for a, b, v in V.W]
    for i in range(n):
        u = -fh + (i + .5) * 2 * fh / n
        for k in range(n):
            v = -fh + (k + .5) * 2 * fh / n
            y = fY + u * fs + v * fc
            if y < 0:
                ga += cell
            for a, b, val in wf:
                if a <= y < b:
                    ge += val * cell
    worst_a = max(worst_a, abs(conv(A) - ga), abs(conv(E) - ge))
print(f"max error, masses {worst_m:.2e}, areas {worst_a:.2e}")
assert worst_m < 2e-3 and worst_a < 1e-2

# negative controls: make lambda larger; the check must then fail somewhere.
saved = V.LAM
V.LAM = V.step([60, 52, 35, 0])
V.MAX_DEPTH = 24
ex, ac, dp, fails, _ = V.run_slice(("S", 0))
print(f"negative control (S) with inflated lambda: {len(fails)} failing boxes (expected > 0)")
assert fails
V.LAM = saved
print("selftest passed")
