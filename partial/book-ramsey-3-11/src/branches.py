"""Enumerate the branches (D, H) at order 28.

Why D is in {11..15}:
  * D <= 15: among D red neighbours S (inner red degree <= 2) a blue pair has at
    least D-2-d_H(u)-d_H(w)+c_H(u,w) blue pages inside S. D >= 17 gives >= 11.
    D = 16 forces H to be 2-regular with every red 2-path closed, i.e. disjoint
    triangles, and 3 does not divide 16.
  * D >= 11: summing (cap - codegree) over ordered pairs gives
    sum_v (-3 d^2 + 73 d - 432) >= 0, and the summand is negative for d <= 10.
H is screened only by the elementary blue-page test inside S.
"""
from itertools import combinations

from encode import BLUE_CAP, h_components


def multisets(total, items, start=0):
    if total == 0:
        yield []
        return
    for i in range(start, len(items)):
        if items[i][1] <= total:
            for rest in multisets(total - items[i][1], items, i):
                yield [items[i]] + rest


def all_profiles(D):
    items = [("C", k) for k in range(D, 2, -1)] + [("P", k) for k in range(D, 0, -1)]
    return list(multisets(D, items))


def survives(D, comps):
    edges, _ = h_components(comps)
    nb = [set() for _ in range(D)]
    for a, b in edges:
        nb[a].add(b)
        nb[b].add(a)
    return all(D - 2 - len(nb[u]) - len(nb[w]) + len(nb[u] & nb[w]) <= BLUE_CAP
               for u, w in combinations(range(D), 2) if w not in nb[u])


def name(D, comps):
    return f"d{D}_" + "".join(f"{k}{n}." for k, n in comps).rstrip(".")


def branches():
    for D in range(11, 16):
        for comps in all_profiles(D):
            if survives(D, comps):
                yield D, comps


if __name__ == "__main__":
    for D in range(11, 16):
        a = all_profiles(D)
        print(D, "profiles", len(a), "after page test", sum(survives(D, c) for c in a))
