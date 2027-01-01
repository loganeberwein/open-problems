# Squares of side greater than k cannot be covered by k² + 1 unit squares

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

**AI use:** The proofs were found and checked with Claude Opus (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

## Result

The paper is [`../papers/square-covering/paper.pdf`](../papers/square-covering/paper.pdf) ([source](../papers/square-covering/paper.tex)); it was formerly `proof.pdf` in this folder.
It proves `S(k² + 1) = k` for every `k ≥ 3`, where `S(n)` is
the supremum of the sides of squares coverable by `n` closed unit squares that may rotate and
translate.

* **`k ≥ 5`: new, as far as we know.**
* `k = 3, 4`: new proofs of known results (Januszewski 2009; Sriswasdi,
  [arXiv:2609.15876](https://arxiv.org/abs/2609.15876)).
* `k = 1, 2`: known, cited, not formalized.

This is the statement listed as Soifer's conjecture on the Open Problem Garden. Soifer's stronger
form, that `k² + O(1)` unit squares are not enough, is not addressed by the work in this folder. It is
proved for all sufficiently large `n` in the Lean development
[lean4human/L4H-…-UnitSquareCoverExcessTendsToInfinity](https://github.com/lean4human/L4H-20261216-232551-51B7-UnitSquareCoverExcessTendsToInfinity)
(commit `cd6e110`): for every `K` there is an `N` such that for all `n ≥ N` no square of side greater
than `n` is covered by `n² + K` unit squares. Our result covers every `k ≥ 3` for `n² + 1`. We built
it with its pinned toolchain (Lean 4.35.0); its final theorem `wishpool_solution` depends only on
`propext`, `Classical.choice` and `Quot.sound`.

## k² + 2 (in progress)

The aim is `S(k² + 2) = k` for every `k ≥ 3`. **It is not yet proved in Lean for `k ≥ 7`:** one of the
two inequalities it needs, `CornerInequality`, is checked only outside Lean.

| Part | Range | Status |
|---|---|---|
| `S(11) = 3`, `S(18) = 4`, `S(27) = 5`, `S(38) = 6` (`SquareCover.Grid12.K3.S11`, `K4.S18`, `K5.S27`, `K6.S38`) | k = 3–6 | [Proved] in Lean, no assumptions |
| The layer measure has total mass `k² + 2.279` (`SquareCover.Layer.layer_mass`) | k ≥ 6 | [Proved] in Lean |
| Counting principle for that measure (`SquareCover.Layer.tolerant_principle`, `count_patches`) and `SquareCover.Layer.S_layer` | k ≥ 6 | [Proved] in Lean **assuming** the two inequalities below |
| `SquareCover.Layer.SideInequality`: a square missing the corner patches has mass at most 1 (`SquareCover.Layer.Side.sideInequality`) | k ≥ 6 | [Proved] in Lean |
| `SquareCover.Layer.CornerInequality`: every square has mass at most `1 + 1/500` | k ≥ 6 | [Computed]: integer box certificate; not yet in Lean |
| `S(k² + 2) = k` (`SquareCover.S_sq_add_two_of_inequalities`) | k ≥ 3 | [Proved] in Lean **assuming** `CornerInequality` and `SideInequality` for k ≥ 7 |

## k² + 3

| Statement | Range | Status |
|---|---|---|
| 12 unit squares cover a square of side 3.007, so `S(12) > 3` (`SquareCover.C3.S12_gt_three`) | k = 3 | [Proved] in Lean |
| `S(28) = 5`, `S(39) = 6`, `S(52) = 7`, `S(67) = 8`, `S(84) = 9` (`SquareCover.S28`, `S39`, `S52`, `S67`, `S84`) | k = 5–9 | [Proved] in Lean |
| `S(k² + 3) = k` | k ≥ 10 | [Computed]: exact integer checks in [`certificates-c3/`](certificates-c3/). **Not proved in Lean:** the Lean proof (`SquareCover.no_cover_ge_10`) has no `sorry` in its source, but it has **not been compiled** here |
| `S(19) = 4` | k = 4 | Open |

The counterexample to `S(12) = 3` is not ours first: a cover of a square of side `3.01362…` by 12 unit
squares, larger than our 3.007, was found earlier by R. Chi and is reported on
[MathWorld](https://mathworld.wolfram.com/SquareCovering.html) (citing Pegg, 2026). The `certificates-c3` checks were not run again here. The principles used with them
(`SquareCover.C3.uniform_principle`, `count_patches`, `tolerant_principle`, `no_two_sides`) are proved
in Lean, and `lean/C3AxiomCheck.lean` lists their axioms.

The case k = 2 (`S(6) = 2`) is not part of this work: it was conjectured by Dósa, Lángi and Tuza
([arXiv:2601.16535](https://arxiv.org/abs/2601.16535), Conjecture 1.1) and proved, partly by computer,
in a preprint of Chao Xu and Yajie Zhao ([arXiv:2612.22711](https://arxiv.org/abs/2612.22711)).

For k = 5–9 the upper bound is a certificate of 742 kernel-checked files in `lean/SquareCover/Lines/`
(generators in `lean/gen/lines/`, untrusted); the lower bound is the k × k grid. Each file needs up
to about 4 GB of memory, so build them a few at a time:

```
cd lean
lake build SquareCover.K5to9
lake env lean K5to9AxiomCheck.lean
```

For this check the files were compiled one by one with `lean` (Lean 4.37.1, Mathlib v4.37.1) rather
than through `lake build`. All ten theorems listed by `K5to9AxiomCheck.lean` use only `propext`,
`Classical.choice` and `Quot.sound`.

The Lean sources for k ≥ 10 are in `lean/SquareCover/Sound/` and `lean/SquareCover/Aff/`, with the
3,032 generated kernel files. **They have not been compiled here and nothing in them counts as proved.**
The build order is in the README in `lean/SquareCover/Aff/` and in `MAC-QUEUE.md` at the repository root. `lean/SquareCover/Sound/Nineteen.lean`
and [`certificates-19-squares/`](certificates-19-squares/) are partial work on `S(19)`, which stays open.

The axioms of the k² + 2 theorems are listed by `lean/LayerAxiomCheck.lean` and `lean/Grid12AxiomCheck.lean`.

## What has been checked, and how

### 1. Checked in Lean, with no assumptions

The main theorem is machine-checked for every `k ≥ 3`:

| Result | Theorem |
|---|---|
| `S(k² + 1) = k` | `SquareCover.square_cover_sq_add_one` |
| For every real `L > k`, no `k² + 1` closed unit squares cover `[0, L]²` | `SquareCover.no_cover_sq_add_one` |
| The local inequalities (S) and (C), for every tilt | `SquareCover.Final.localS`, `Final.localC` |
| Weight principle, with the scaling step | `SquareCover.weight_principle`, `covers_box_of_covers_closedSq` |
| `S(26) = 5`, by a separate integer certificate | `SquareCover.K5.S26`, `K5.not_covers_26` |
| `S(10) = 3` and `S(17) = 4`, by certificates of total weight 10.6 and 17.478 | `SquareCover.K3.S10`, `K4.S17` |
| Slack of (S) at `θ = 0.06` is at least `11/20000` (lowest vertex at height ≤ 0) | `SquareCover.Large.slack_theta006` |
| A square of `μ_5`-mass between 0.9994 and 0.9995 | `SquareCover.Large.F_Q0_eq` |
| No measure of the same shape (quarter step functions, `w ≤ 1/2`) reaches mass `k² + 2` | `SquareCover.Family.family_fails` |
| No gain from a single corner | `SquareCover.corner_no_gain` |
| Sriswasdi's inequalities: forced at `k = 4`, solvable at `k = 5` | `SquareCover.Sriswasdi.forced4`, `area4`, `bound5`, `all_inequalities5`, `grid_fails_to_exclude` |

The statement in Lean:

```lean
theorem square_cover_sq_add_one (k : ℕ) (hk : 3 ≤ k) :
    IsGreatest {L : ℝ | Covers (k * k + 1) (box L)} k
```

`Covers N A` says there are `N` closed unit squares, each given by a centre and a unit vector along
one side, whose union contains `A`; `box L` is `[0, L]²`
(see `lean/SquareCover/Principle.lean`).

Section 3 of the paper (small tilt, `0 < θ ≤ 0.06`) is proved directly. The large-tilt part of
Section 4 is a box subdivision in exact rational arithmetic, checked by kernel `decide`, with
`t = tan(θ/2)` as parameter, so no trigonometry and no floating point enter.

### 2. Independent checks outside Lean

These are no longer needed for the theorem. The large-tilt inequalities, (S) and (C′) for
`0.06 ≤ θ ≤ π/4`, were also checked by three programs:

| Checker | Arithmetic | Result |
|---|---|---|
| [`original/verify_gadget.cpp`](original/verify_gadget.cpp) | doubles, directed rounding | (C′) 1,783,348 boxes / 1,146,986 leaves; (S) 3,913,080 / 2,070,012; all accepted |
| [`verify_independent/verify_large_tilt.py`](verify_independent/verify_large_tilt.py) | exact rationals, no floating point | **same counts box for box**; accepted leaves fill the region by volume |
| [`verify_third/independent_verify.cpp`](verify_third/independent_verify.cpp) | doubles, widened outward with `nextafter` | all accepted, **different counts** (C′ 1,788,424 / 1,149,524; S 4,346,328 / 2,286,636); also all accepted for `t ≥ 21/2048` (θ ≈ 0.0205) |

`original/verify_gadget.cpp` must be compiled with `-frounding-math -ffp-contract=off`, the third
checker with `-ffp-contract=off`. The Python verifier does not depend on any rounding assumption.

The `k = 5` certificate is also checked by `original/verify_k5_exact.py` (run from `original/`):
22 angles, 716 points, maximum weight 988 ≤ 1000, total 26100.

## Paper statements and Lean statements

[`lean/Statement.lean`](lean/Statement.lean) restates the definitions and these theorems.

| Paper | Lean statement | Difference |
|---|---|---|
| Theorem, first part: for k ≥ 3, μ_k(Q) ≤ 1 for every open unit square Q | `mass_le_one` | μ_k is stated as the function Q ↦ mass (area integral plus segment integrals), not as a measure object; the project also has the measure `mu` |
| Covering a square of side > k takes at least k²+2 unit squares | `no_cover_sq_add_one`: k²+1 closed unit squares do not cover [0,L]² for any L > k | same content; fewer than k²+1 squares is the special case with repeated squares |
| S(k²+1) = k, where S(n) is the supremum of the coverable sides | `square_cover_sq_add_one`: k is the **greatest** coverable side | **Lean is stronger:** the supremum is attained |
| S(10) = 3, S(17) = 4, S(26) = 5 | `S10`, `S17`, `S26` | as above |

Squares are closed, placed by a centre and a unit direction; the covered square is [0,L]².

## Verification

[`lean/`](lean/): Lean 4.37.1, Mathlib v4.37.1. No `admit`, new axioms, `unsafe` or `native_decide`;
the source has no `sorry`. The k ≥ 10 files in `Sound/` and `Aff/` are not compiled, and no result
marked [Proved] depends on them. `lean/axioms.txt` lists the axioms of the final theorems: only `propext`,
`Classical.choice`, `Quot.sound`.

```
cd lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The certificates for `k = 3, 4` are `lean/gen/cert_k3.json` and `cert_k4.json`; `lean/gen/gen_small.py` writes
the Lean files from them. The margin boxes are written by `lean/scripts/GenMargin.lean` and the family file
by `lean/gen/gen_family.py`.

The certificate files are large. The 22 files `SquareCover/K5Check/S*.lean` each need about 1.5 GB
of memory, so on a machine with 16 GB build them a few at a time
(`lake build SquareCover.K5Check.S0 ... S5`, and so on). The files under `SquareCover/Large/Data/`
are written by `lean/scripts/Gen.lean`.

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
