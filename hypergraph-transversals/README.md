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
| 2kτ = 3n is attained by a 3-regular k-uniform hypergraph for every k ≥ 2 | `conjecture13_attained` |
| 7-uniform, Δ ≤ 3: 10τ ≤ n + 3m, so θ₃,₇ ≤ 8/35 | `cm7`, `theta37_le_CM` |
| Füredi's theorem for 3-uniform multi-hypergraphs; Shannon's theorem | `furedi_three`, `Shannon.shannon` |
| 85τ ≤ 18n + 14m | `eightyFive` |
| 288τ ≤ 51n + 59m | `theoremD` |
| maximum degree ≤ 4: 306τ ≤ 51n + 68m − n₄ (n₄ = number of degree-4 vertices) | `theoremC` |
| a 4-regular linear critical hypergraph on 30 vertices and 24 edges with τ = 8; deleting any vertex leaves a connected critical hypergraph with τ = 7 | `Y30_τ`, `Y30_linear`, `Y30_critical`, `Y30_delV_τ`, `Y30_delV_critical`, `Y30_delV_connected` |
| earlier, weaker bounds (implied by the rows above): 4-regular 1440τ ≤ 491n; c₅ ≤ 491/2592 | `fourRegular_sup`, `c5_upper`, `erdos_tuza_q5` |
| 243τ ≤ 46(n + m); c₅ ≤ 46/243 | `twoFortyThree_unconditional`, `c5_upper_fortySix` |
| 4-regular: 135τ ≤ 46n, so θ₄,₅ ≤ 46/135 < 12/35 | `fourRegular_fortySix`, `sSup_ratios4_le_fortySix` |
| 3/16 ≤ c₅ | `c5_lower` |
| 12/65 ≤ q(5) ≤ 46/243 and q(5) ≤ c₅ | `q5_lower`, `q5_upper`, `q5_le_c5` |
| 66τ ≤ 12n + 13m when the vertices of degree ≥ 4 form no triangle | `theoremB` |
| 16τ ≤ 3(n + m) when they span no Berge cycle of length 2 to 10 | `theoremC_girth` |

The Lean project also states some theorems with unproved hypotheses as explicit arguments; see
[`lean/README.md`](lean/README.md). They are not listed here and not used in the papers.

## Verification

See [`lean/README.md`](lean/README.md) (Lean 4.37.1, Mathlib v4.37.1). No `sorry`, `admit`, added
axiom, `unsafe` or `native_decide`; the final theorems depend only on `propext`, `Classical.choice`
and `Quot.sound` (`lean/axioms.txt`).

```
cd lean
lake exe cache get
python scripts/th_gen.py   # generates the certificates (105 MB, not committed)
python scripts/th_hash.py
lake build
lake env lean AxiomCheck.lean
```

## AI use

The proofs were found with Claude Opus 5.6 and checked with Claude Opus 5.5 (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet 5.6. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

## References

- M. A. Henning and A. Yeo, *Transversals in regular uniform hypergraphs*, J. Graph Theory 105 (2024), 468–485 (Conjectures 12 and 13).
- M. A. Henning and A. Yeo, *Transversals in Hypergraphs* (Springer), Conjecture 18.6, a second reference.
- E. Shan, Upper bounds on the transversal number of intersecting hypergraphs and applications to finite geometry, arXiv:2612.20621 (2026).
- J. M. Campbell, On a problem of Erdős and Tuza concerning hypergraph transversals, arXiv:2612.09852 (2026). The gadget idea and Lemma B extend this paper's Lemmas 2 and 4.
- M. Stehlík, critical hypergraphs satisfy m ≥ 2τ − 1 (as cited by Campbell).
