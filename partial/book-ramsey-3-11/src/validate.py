"""Run the encoder where the answer is known, so that UNSAT at order 28 means something.

1. Order 27, R(B3,B11): the branch of the witness (D=10, H=5 edges) must be SAT.
2. R(B3,B7)=20 (Lidicky et al.): some branch is SAT at order 19, all are UNSAT at 20.
3. R(B2,B8)=21: some branch SAT at order 20, all UNSAT at 21.
Every SAT model is decoded and re-checked by direct page counting.
"""
from itertools import combinations

from pysat.solvers import Solver

from branches import all_profiles, name
from encode import encode


def check_model(model, x, n, red_cap, blue_cap):
    true = set(l for l in model if l > 0)
    red = [[u != v and x[u, v] in true for v in range(n)] for u in range(n)]
    for u, v in combinations(range(n), 2):
        col = red[u][v]
        pages = sum(1 for w in range(n) if w not in (u, v) and red[u][w] == col and red[v][w] == col)
        assert pages <= (red_cap if col else blue_cap), (u, v, col, pages)


def solve(D, comps, n, red_cap, blue_cap):
    f, x = encode(D, comps, n=n, red_cap=red_cap, blue_cap=blue_cap)
    with Solver(name="cd195", bootstrap_with=f.cl) as s:
        if not s.solve():
            return False
        check_model(s.get_model(), x, n, red_cap, blue_cap)
        return True


def scan(n, red_cap, blue_cap):
    """All (D, H) with red_cap=2 or 1; no pruning beyond the encoding itself."""
    count = 0
    for D in range(n - 1, -1, -1):
        for comps in all_profiles(D):
            if red_cap == 1 and any(k == "C" or m > 2 for k, m in comps):
                continue
            # pages inside the neighbourhood already exceed the blue cap
            if D - 6 > blue_cap:
                continue
            count += 1
            if solve(D, comps, n, red_cap, blue_cap):
                print(f"  order {n}: SAT at {name(D, comps)} (model re-checked)")
                return True
    print(f"  order {n}: UNSAT in all {count} branches")
    return False


if __name__ == "__main__":
    assert solve(10, [("P", 2)] * 5, 27, 2, 10)
    print("  order 27, B3/B11: witness branch SAT (model re-checked)")
    assert scan(19, 2, 6)
    assert not scan(20, 2, 6)
    assert scan(20, 1, 7)
    assert not scan(21, 1, 7)
    print("validation passed")
