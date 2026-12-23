# Squares of side greater than k cannot be covered by k² + 1 unit squares (claimed)

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

**AI use:** proofs found with Claude Opus 5.6 (Anthropic), checked by Claude Opus 5.5, formalized
and verified with Claude Code. The formalization was done with Claude Sonnet 5.6; a hostile review
of the paper was done with Claude Opus. The formalization is partial: see below.

**Not refereed.**

## Claim

[`proof.pdf`](proof.pdf) ([source](proof.tex)): `S(k² + 1) = k` for every `k ≥ 3`, where `S(n)` is
the supremum of the sides of squares coverable by `n` closed unit squares that may rotate and
translate.

* **`k ≥ 5`: claimed as new.**
* `k = 3, 4`: new proofs of known results (Januszewski 2009; Sriswasdi,
  [arXiv:2609.15876](https://arxiv.org/abs/2609.15876)).
* `k = 1, 2`: known, cited, not formalized.

This is the statement listed as Soifer's conjecture on the Open Problem Garden. Soifer's stronger
form, that `k² + O(1)` unit squares are not enough, is **not** addressed.

## What has been checked, and how

### 1. Checked in Lean

| Result | Theorem |
|---|---|
| Weight principle, with the scaling step | `SquareCover.weight_principle`, `covers_box_of_covers_closedSq` |
| `S(26) = 5`, unconditional (integer certificate) | `SquareCover.K5.S26`, `K5.not_covers_26` |

Also in Lean: `k²` squares cover side `k` (`covers_grid`), and a **conditional** theorem,
`SquareCover.Gen.S_sq_add_one`: `S(k² + 1) = k` for all `k ≥ 3` *assuming* the local inequalities
(S) and (C) (the hypotheses `Gen.LocalS` and `Gen.LocalC`). Lean does not check (S) or (C).

### 2. Computer-verified outside Lean

The large-tilt inequalities, (S) and (C′) for `0.06 ≤ θ ≤ π/4`, by three checkers:

| Checker | Arithmetic | Result |
|---|---|---|
| [`original/verify_gadget.cpp`](original/verify_gadget.cpp) | doubles, directed rounding | (C′) 1,783,348 boxes / 1,146,986 leaves; (S) 3,913,080 / 2,070,012; all accepted |
| [`verify_independent/verify_large_tilt.py`](verify_independent/verify_large_tilt.py) | exact rationals, no floating point | **same counts box for box**; accepted leaves fill the region by volume |
| [`verify_third/independent_verify.cpp`](verify_third/independent_verify.cpp) | doubles, widened outward with `nextafter` | all accepted, **different counts** (C′ 1,788,424 / 1,149,524; S 4,346,328 / 2,286,636); also all accepted for `t ≥ 21/2048` (θ ≈ 0.0205) |

`original/verify_gadget.cpp` must be compiled with `-frounding-math -ffp-contract=off`, the third
checker with `-ffp-contract=off`. The Python verifier does not depend on any rounding assumption.

The `k = 5` certificate is also checked by `original/verify_k5_exact.py` (run from `original/`):
22 angles, 716 points, maximum weight 988 ≤ 1000, total 26100.

### 3. Checked by hand only

* **Section 3 of the paper**: (S) and (C′) for small tilt, `0 < θ ≤ 0.06`.
* The short steps of Section 2 that lead from the computed (C′) to (C): the split lemma, the
  symmetry reduction and the limit `θ = 0`.

So the general theorem is not machine-checked: only `k = 5` is complete in Lean.

Not provided or checked: the certificates for `k = 3, 4` mentioned in the paper's second proof
section (those cases are known results and also follow from the main theorem).

## Lean

[`lean/`](lean/): Lean 4.37.1, Mathlib v4.37.1. No `sorry`, `admit`, new axioms, `unsafe` or
`native_decide`. `lean/axioms.txt` lists the axioms of the final theorems: only `propext`,
`Classical.choice`, `Quot.sound`.

```
cd lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The 22 files `SquareCover/K5Check/S*.lean` each need about 1.5 GB of memory. On a machine with
16 GB, build them a few at a time (`lake build SquareCover.K5Check.S0 ... S5`, and so on).

### The reduction used for k = 5

A tilted unit square with `t = tan(θ/2)` contains a set of points exactly when, in its own
coordinates, their projections spread by less than one side. Which lattice differences `(i, j)`
fit is decided by the signs of the quadratics `q_{i,j}(t) = (6+i)t² − 2jt + (6−i)`. The interval
of angles is cut into 43 cells; on each, every difference that fits at an angle of the cell also
fits at one of two rational sample angles. That reduces "every open unit square has weight at most
1000" to a sliding-window maximum at 22 rational angles, run by kernel `decide`. Symmetries of
the certificate reduce all orientations to `0 ≤ θ ≤ 45°`. The generator is `lean/gen/gen_k5.py`
(untrusted: everything it outputs is rechecked by the kernel).

## Notes on the computer checks

Coverage of the parameter region: (S) has period 1 in the horizontal offset; outside
`Y ∈ [−3/4, 3/2]` the segment mass is zero; in (C′), outside `X, Y ∈ [−3/4, 3/2]` one of `T1, T2`
is zero; `t = tan(θ/2)` runs over `[61/2048, 849/2048]`, which contains `θ ∈ [0.06, π/4]`.
`verify_independent/selftest.py` includes a negative control (an inflated `λ` makes boxes fail).

Logs: `original/gadget_rerun.txt`, `original/k5_rerun.txt`, `verify_independent/full_run.txt`,
`verify_third/run_t61.txt`, `verify_third/run_t21.txt`.
