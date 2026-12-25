# R(B3, B11) = 28

`B_s` is the book of `s` triangles on a common edge. **R(B3, B11) = 28.**

Lean theorem: `Book.book_ramsey_B3_B11` (in `lean/Book/Main.lean`). At present it also trusts the
Lean compiler through `native_decide`; see "Lean proof" below.

**This value is not new.** [Leaps in Bounds](https://leapsinbounds.org/constants/book-ramsey-3-11/)
already lists it: lower bound 28 (kimu3-slime, 2026-11-30), upper bound 28 with a Lean proof by
Ruslan Varfolomeev ([PR 392](https://github.com/daniel-munro/leaps-in-bounds/pull/392), merged
2026-12-10). This project is an independent SAT-based confirmation. Their proof was not built or
run here.

> **What is in this folder:** `README.md`, `src/`, `lean/` (with the 28 LRAT certificates in
> `lean/certs/`) and `witness/`. Not included: the 1.5 GB `proofs/` folder, the generated `cnf/`
> and `drat/` files, `results/` and `third_party/`, which parts of the text below refer to.
> To rebuild the Lean proof only `lean/` is needed. The DRAT runs described below were done
> locally and cannot be re-checked from this folder alone.
>
> **AI use:** The proofs were found and checked with Claude (Anthropic); the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.
>
> Author: Logan Eberwein.

## Lower bound: R >= 28

The red graph on the 27 lines of a cubic surface (red = the lines meet; srg(27,10,1,5), the
complement of the Schläfli graph) has 1 page on every red edge and 10 on every blue edge.
`python src/lower_bound.py` checks this and writes `witness/red_adjacency_27.txt`.

## Upper bound: R <= 28

Let G be the red graph of a colouring of K_28 with neither book. Then

* red edge uv: codegree c(u,v) <= 2;
* blue pair uv: blue pages = 26 - d(u) - d(v) + c(u,v) <= 10, so c(u,v) <= d(u) + d(v) - 16;
* summing the slack over ordered pairs: sum_v f(d_v) >= 0, where f(d) = -3d^2 + 73d - 432;
* hence 11 <= max degree <= 15, and a maximum red neighbourhood induces disjoint paths and cycles.

Two SAT runs settle it. Both are UNSAT everywhere.

| run | split | formulas | DRAT proofs | drat-trim |
|---|---|---|---|---|
| Xu-style | max degree D = 11..15 and the shape of its neighbourhood | 691 | `proofs/` (1.5 GB) | 691 VERIFIED |
| used by Lean | max degree D = 0..27 only | 28 | `lean/drat/` | 28 VERIFIED |

Branches per degree in the first run (after removing shapes that already violate a blue-page
inequality): D=11: 156, D=12: 232, D=13: 178, D=14: 108, D=15: 17. No branch is open.

The second run needs none of the inequalities above: two book conditions, "vertex 0 has maximum
degree D with neighbours 1..D", and lexicographic symmetry breaking are enough.

```
python src/run.py          # 691 branches, ledger in results/ledger.csv
python src/check.py        # drat-trim on all of them, results/check.csv
```

## Lean proof

`lean/Book/Main.lean`, theorem `Book.book_ramsey_B3_B11 : Arrows 28 ∧ ∀ N < 28, ¬ Arrows N`,
with `Arrows` defined in `lean/Book/Statement.lean`. No Mathlib and no `sorry`.

* The CNF is generated inside Lean (`Book/Encoding.lean`) and proved sound (`Book/Sound.lean`,
  `Book/Main.lean`), so no DIMACS file is trusted.
* The 28 LRAT certificates in `lean/certs/` are checked by Lean's verified LRAT checker.
* The lower bound is checked by the kernel (`decide`).
* **Trust:** the certificate checks use `native_decide`. Besides `propext`, `Classical.choice`
  and `Quot.sound`, the theorem depends on 28 compiler-trust axioms. The public proof in PR 392
  reports only the three standard axioms.

Reproduce, from `lean/` (Lean v4.37.1):

```
lake build Book.Encoding
lake env lean --run Gen.lean   # writes cnf/d0..d27.cnf from the Lean definitions
python solve.py                # CaDiCaL -> certs/ (LRAT) and drat/ (DRAT), then drat-trim
lake build
lake env lean Negative.lean    # should print true, false, false, false
```

Lake does not notice changes to the certificate files; delete `lean/.lake` to force a recheck.

## Third-party code

`third_party/drat-trim/drat-trim.c` was downloaded from
<https://github.com/marijnheule/drat-trim> (SHA-256
`d834b649f437e091597f5347f259b9f681087f89ca0844d0cee250a1a1a0c2ee`), unmodified, and built with
Lean's bundled clang using the small headers in `third_party/shim/`
(`third_party/build_drat_trim.sh`). CaDiCaL 3.0.1 is the copy shipped with Lean.
