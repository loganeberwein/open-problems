# Transversals of 5-uniform hypergraphs

New upper bounds on the transversal number τ of 5-uniform hypergraphs, with a complete Lean 4 formalization. Here n is the number of vertices, m the number of edges, and τ the smallest number of vertices meeting every edge.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

## Results

| Result | Statement | Previously known | Lean |
|---|---|---|---|
| Theorem 1 | 18τ ≤ 3n + 4m for every 5-uniform hypergraph | — | `theorem1` |
| Henning–Yeo θ₃,₅ conjecture | every 3-regular 5-uniform hypergraph has τ ≤ 3n/10, and this is sharp | open (intersecting case only, Shan 2026) | `corollary2`, Target 2 |
| Henning–Yeo weighted conjecture, Δ ≤ 3 | 44τ ≤ 9n + 7m when the maximum degree is at most 3 | open | `corollary1` |
| Theorem D | 288τ ≤ 51n + 59m for every 5-uniform hypergraph | — | `theoremD` |
| Henning–Yeo θ₄,₅ conjecture | every 4-regular 5-uniform hypergraph has τ ≤ 491n/1440 < 12n/35 | open; best known 26/75 | `fourRegular_sup` |
| Tuza constant c₅ | 3/16 ≤ c₅ ≤ 491/2592 ≈ 0.18943 | 3/16 ≤ c₅ ≤ 1/5 | `c5_lower`, `c5_upper` |
| Erdős–Tuza constant q(5) (connected) | 12/65 ≤ q(5) ≤ 491/2592 | open | `erdos_tuza_q5` |
| Theorem C | 18τ ≤ 3n + 4m − n₄/17 when Δ ≤ 4 (n₄ = number of degree-4 vertices) | — | Target 10 |
| Obstruction | a 30-vertex linear 4-regular hypergraph on which every vertex-degree weighting fails to reach 44τ ≤ 9n + 7m | — | Target 13 |

The general Henning–Yeo conjecture 44τ ≤ 9n + 7m remains open; the 30-vertex example shows that degree-only weightings cannot prove it.

## Verification status

All results above are formalized in `lean/` (Lean 4.37.1, Mathlib v4.37.1). `lake build` succeeds with no `sorry`, `admit`, new axiom, `unsafe` or `native_decide`; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/axioms.txt`). `lean/README.md` lists every formalized statement and notes where the formalization differs from the written argument. The results have not been peer reviewed. A written paper is in preparation.

To check:

```
cd lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## AI use

The proofs were found with Claude Opus 5.6 (Anthropic), checked by Claude Opus 5.5, and formalized in Lean with Claude Code. Problem selection, direction and verification decisions were made by the author.

## References

- M. A. Henning and A. Yeo, *Transversals in Hypergraphs* (Springer), Conjecture 18.6, and their conjectures on θ₃,ₖ and θ₄,ₖ for regular uniform hypergraphs.
- E. Shan, Upper bounds on the transversal number of intersecting hypergraphs and applications to finite geometry, arXiv:2612.20621 (2026).
- J. M. Campbell, On a problem of Erdős and Tuza concerning hypergraph transversals, arXiv:2612.09852 (2026). The gadget idea and Lemma B extend this paper's Lemmas 2 and 4.
- M. Stehlík, critical hypergraphs satisfy m ≥ 2τ − 1 (as cited by Campbell).
