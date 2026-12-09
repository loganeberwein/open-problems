"""Finite form of the Erdős–Turán conjecture: is there A ⊆ [0, N] with A + A ⊇ [0, N]
and every n ≤ N having at most K representations n = a + a' (a ≤ a')?
SAT encoding (CaDiCaL via python-sat). Prints the first N where each K fails."""
import sys, time
from pysat.formula import IDPool
from pysat.card import CardEnc, EncType
from pysat.solvers import Cadical153


def solve(N, K):
    pool = IDPool()
    x = lambda a: pool.id(('x', a))
    cnf = []
    for n in range(N + 1):
        ys = []
        for a in range(0, n // 2 + 1):
            b = n - a
            y = pool.id(('y', a, b))
            cnf += [[-y, x(a)], [-y, x(b)], [y, -x(a), -x(b)]]
            ys.append(y)
        cnf.append(ys)  # n is represented at least once
        if len(ys) > K:
            cnf += CardEnc.atmost(lits=ys, bound=K, vpool=pool, encoding=EncType.seqcounter).clauses
    s = Cadical153(bootstrap_with=cnf)
    ok = s.solve()
    A = None
    if ok:
        m = set(s.get_model())
        A = [a for a in range(N + 1) if x(a) in m]
    s.delete()
    return ok, A


if __name__ == "__main__":
    Nmax = int(sys.argv[1])
    K, N, last, t0 = 1, 0, None, time.time()
    while N <= Nmax:
        ok, A = solve(N, K)
        if ok:
            last, N = A, N + 1
        else:
            print(f"K={K}: possible up to N={N-1} (e.g. {last}); fails at N={N}  t={time.time()-t0:.0f}s", flush=True)
            K += 1
