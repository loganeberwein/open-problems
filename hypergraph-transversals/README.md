# Transversals of 5-uniform hypergraphs

Upper and lower bounds on the transversal number τ of 5-uniform hypergraphs, formalized in Lean 4.
n is the number of vertices, m the number of edges, τ the smallest number of vertices meeting every
edge.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

Papers: [degree three](../papers/degree-three-hypergraphs/paper.pdf),
[the Tuza constant](../papers/tuza-constant-five/paper.pdf).

## Results (all machine-checked, no hypotheses)

| Statement | Lean name |
|---|---|
| 18τ ≤ 3n + 4m for every 5-uniform hypergraph | `theorem1` |
| maximum degree ≤ 3: 44τ ≤ 9n + 7m, and τ ≤ n/5 + m/6 | `corollary1`, `west_bound_five` |
| θ₃,₅ = 3/10 (Henning–Yeo Conjecture 13 at k = 5) | `theta35` |
| 3-regular k-uniform examples with 2kτ = 3n, every odd k ≥ 5; θ₃,₇ ≥ 3/14 | `sharp_every_odd`, `theta37_ge` |
| 85τ ≤ 18n + 14m | `eightyFive` |
| 243τ ≤ 46(n + m); c₅ ≤ 46/243 | `twoFortyThree_unconditional`, `c5_upper_fortySix` |
| 4-regular: 135τ ≤ 46n, so θ₄,₅ ≤ 46/135 < 12/35 | `fourRegular_fortySix`, `sSup_ratios4_le_fortySix` |
| 3/16 ≤ c₅ | `c5_lower` |
| 12/65 ≤ q(5) ≤ 46/243 and q(5) ≤ c₅ | `q5_lower`, `q5_upper`, `q5_le_c5` |
| 66τ ≤ 12n + 13m when the vertices of degree ≥ 4 form no triangle | `theoremB` |
| 16τ ≤ 3(n + m) when they span no Berge cycle of length 2 to 10 | `theoremC_girth` |

The Lean project also states some theorems with unproved hypotheses as explicit arguments; see
[`lean/README.md`](lean/README.md). They are not listed here and not used in the papers.

## Checking

See [`lean/README.md`](lean/README.md) (Lean 4.37.1, Mathlib v4.37.1). No `sorry`, `admit`, added
axiom, `unsafe` or `native_decide`; the final theorems depend only on `propext`, `Classical.choice`
and `Quot.sound` (`lean/axioms.txt`).

## AI use

The proofs were found with Claude Opus 5.6 (Anthropic), checked by Claude Opus 5.5, and formalized
in Lean with Claude Code. Problem selection, direction and verification decisions were made by the
author.
