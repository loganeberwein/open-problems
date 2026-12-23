"""Order-27 witness for R(B3,B11) >= 28.

Red graph: the collinearity graph of the generalized quadrangle GQ(2,4), i.e. the
complement of the Schlafli graph, built from the 27 lines on a cubic surface:
a_i, b_i (i=1..6) and c_ij (15), with red = "the two lines meet".
The check counts pages of every spine directly and uses no library.
"""
from itertools import combinations
from pathlib import Path

lines = [("a", i) for i in range(6)] + [("b", i) for i in range(6)]
lines += [("c", frozenset(p)) for p in combinations(range(6), 2)]


def meet(x, y):
    (s, i), (t, j) = sorted([x, y], key=lambda l: l[0])
    if s == t:
        return s == "c" and not (i & j)
    if (s, t) == ("a", "b"):
        return i != j
    return i in j  # a_i or b_i meets c_jk


n = len(lines)
red = [[u != v and meet(lines[u], lines[v]) for v in range(n)] for u in range(n)]
red_pages, blue_pages = set(), set()
for u, v in combinations(range(n), 2):
    col = red[u][v]
    pages = sum(1 for w in range(n) if w not in (u, v) and red[u][w] == col and red[v][w] == col)
    (red_pages if col else blue_pages).add(pages)

print("vertices", n, "red degrees", sorted({sum(r) for r in red}))
print("pages on red spines", sorted(red_pages), "on blue spines", sorted(blue_pages))
assert max(red_pages) <= 2 and max(blue_pages) <= 10
root = Path(__file__).resolve().parent.parent
(root / "witness").mkdir(exist_ok=True)
(root / "witness" / "red_adjacency_27.txt").write_text(
    "\n".join("".join("1" if b else "0" for b in r) for r in red) + "\n")
print("OK: no red B3 and no blue B11 on 27 vertices, so R(B3,B11) >= 28")
