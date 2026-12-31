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
| 6-uniform, Δ ≤ 3: 6τ ≤ n + m | `six_tau_le` |
| θ₃,₇ ≤ 67/294 | `theta37_bound`, `theta37_le` |
| case results for c₅ = 3/16 (not a proof of it; hypotheses in [lean/README.md](lean/README.md)): reducible configurations in the triangle, 2-cycle and crowded-edge cases | `theorem16`, `theorem17`, `theorem18`, `theorem20`, `theorem21`, `lemma22` |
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
| random greedy truncated at any odd depth: τ ≤ number of rejected vertices | `Greedy5.τ_le_truncation` |
| a minimal counterexample to 16τ ≤ 3(n + m) has maximum degree ≤ 4 (does not prove the inequality) | `Greedy5.deg_le_four_of_minimal` |
| greedy rejects a vertex of degree d with probability ≤ 1 − ∫₀¹(1 − t⁴)ᵈ | `Greedy5.rejection_bound` |
| on a tree-like radius-3 ball, the depth-3 rejection probability is given by the tree recursion, monotone in the outer degrees | `Greedy5.TreeBall.prob_A₃`, `Greedy5.PT_mono_d₂`, `Greedy5.PT_anti_d₁` |
| discharging weights exist iff a Hall-type condition holds, when every vertex lies on an edge | `Greedy5.discharging_iff_hall` |

The Lean project also states some theorems with unproved hypotheses as explicit arguments; see
[`lean/README.md`](lean/README.md). They are not listed here and not used in the papers.

## Paper statements and Lean statements

[`lean/Statement.lean`](lean/Statement.lean) restates the definitions and the theorems below.
Numbers are those of the [degree-three paper](../papers/degree-three-hypergraphs/paper.pdf) (I) and the
[Tuza paper](../papers/tuza-constant-five/paper.pdf) (II).

| Paper | Lean statement | Difference |
|---|---|---|
| I 3.1, II 1.1: 18τ ≤ 3n+4m | `theorem1` | none |
| I 4.1, 4.3: Δ ≤ 3 | `corollary1`, `west_bound_five` | none (multiset edges: `west_bound_five_multi` in the project) |
| I: θ₃,₅ = 3/10 | `theta35` | none |
| I 4.5, 4.6: sharp 3-regular examples | `sharp_every_odd`, `conjecture13_attained` | none |
| I 5.3, II 2.3: 288τ ≤ 51n+59m | `theoremD` | none |
| I 5.4: 85τ ≤ 18n+14m | `eightyFive` | none |
| I 5.6: 44τ ≤ 9n+7m on two classes | `henningYeo_noTwoBig`, `henningYeo_fewBig` | none |
| I 6.1 (Füredi) | `furedi_three` | Lean takes rational weights; the paper does not restrict them to be rational |
| I 6.2: 10τ ≤ n+3m, 7-uniform, Δ ≤ 3 | `cm7` | none |
| I 6.3: 3/14 ≤ θ₃,₇ ≤ 67/294 | `theta37_ge`, `theta37_le` | none |
| II 3.3: Δ ≤ 4 gives 270τ+n₄ ≤ 45n+60m | `sharper` | none |
| II 3.4: 270τ ≤ 48n+55m, 243τ ≤ 46(n+m), 4-regular 135τ ≤ 46n | `twoSeventy_unconditional`, `twoFortyThree_unconditional`, `fourRegular_fortySix` | none |
| II: c₅ ≤ 46/243; θ₄,₅ ≤ 46/135 | `c5_upper_fortySix`, `sSup_ratios4_le_fortySix` | none |
| II 4.3 (B), 4.5 (C) | `theoremB`, `theoremC_girth` | none |
| II 5.3: 12/65 ≤ q(5) ≤ 46/243, q(5) ≤ c₅ | `q5_lower`, `q5_upper`, `q5_le_c5` | q(5) is the infimum of the asymptotically admissible constants |
| II 6.1: a minimal violator is connected and critical, Δ = 4, 3(n+m)−16τ = −1, and each H−v at a degree-4 vertex is connected, critical, with 3(n+m)−16τ = 0 | `section5`, `section5_connected_critical` | `section5` alone **was weaker**: it omits that H itself is connected and critical. `section5_connected_critical` was added for that part |
| II, the theorem after 6.1: a minimal violator has 5m−3n ≥ 25, 25 vertices of degree 4, τ ≥ 10; so τ ≤ 9 gives 16τ ≤ 3(n+m) | `minimal_violator`, `sixteen_of_τ_le_nine` | none |

Definitions used in Lean:

- A hypergraph is a finite vertex set of **natural numbers** with a **set** of edges, each of size 5
  (or k). The papers allow any finite vertex set; this loses nothing. Repeated edges are not
  represented, as in the papers' definition.
- `Connected` means exactly one component, so the empty hypergraph is not connected.
- τ is the minimum size of a transversal.

Not restated in `Statement.lean`: I 4.2, I 5.5, II 2.4 (implied by II 3.4), II 3.2 (`TH.traceHitting`), and the constructions listed in II's table.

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
