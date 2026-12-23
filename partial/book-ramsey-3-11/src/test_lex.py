"""Exhaustive test of the lexicographic-comparison clauses."""
from itertools import product

from pysat.solvers import Solver

from encode import CNF

for k in range(1, 7):
    f = CNF()
    xs = [f.var() for _ in range(k)]
    ys = [f.var() for _ in range(k)]
    f.lex_ge(xs, ys)
    with Solver(name="cd195", bootstrap_with=f.cl) as s:
        for bits in product((0, 1), repeat=2 * k):
            assume = [v if b else -v for v, b in zip(xs + ys, bits)]
            assert s.solve(assumptions=assume) == (bits[:k] >= bits[k:]), (k, bits)
print("lex_ge exact for lengths 1..6")
