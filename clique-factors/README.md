# Clique factors: Hajnal–Szemerédi in Lean and an exact case of the Balogh–Kostochka–Treglown conjecture

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

## Results

| Result | Statement | Lean |
|---|---|---|
| Hajnal–Szemerédi theorem | every graph with maximum degree at most r has an equitable (r+1)-colouring; equivalently, a graph on km vertices with minimum degree at least (k−1)m has a K_k-factor | `hajnal_szemeredi_equitable`, `hajnal_szemeredi_complement`, `hajnal_szemeredi_cliqueFactor` |
| Theorem A (rooted augmentation) | an almost-equitable colouring with one short class of total complement degree at most k(m−1) extends to an equitable one, for classes of any size k | `theorem_A` |
| Theorem B (exact BKT case, one deficient vertex) | for every r ≥ 2 and m ≥ 1, if a graph on rm vertices has d₁ ≥ (r−2)m + 1 and d₂ ≥ (r−1)m, it has a K_r-factor | `theorem_B` |
| Sharpness (r = 4) | for every m ≥ 2 the bound d₁ ≥ 2m + 1 cannot be lowered; at m = 1 it can | `sharpness`, `m_one_factor` |

Theorem B is the case of the Balogh–Kostochka–Treglown conjecture (Electron. J. Combin. 2013, Conjecture 7) in which at most one vertex has degree below (r−1)m. For r = 2 it follows from Chvátal's theorem and for r = 3 from Li–Zhang (arXiv:2612.07708); for r ≥ 4 we found no prior result implying it. The general r = 4 conjecture remains open.

We found no earlier formalization of the Hajnal–Szemerédi theorem in Lean, Isabelle or Coq; Mathlib v4.37.1 lists only its title.

## Verification status

Everything above is formalized in `lean/` (Lean 4.37.1, Mathlib v4.37.1). `lake build` succeeds with no `sorry`, `admit`, new axiom, `unsafe` or `native_decide`; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/axioms.txt`). The results have not been peer reviewed.

```
cd lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

## AI use

The proofs of Theorems A and B were found with Claude Opus 5.6 (Anthropic), adapting the method of Kierstead and Kostochka, checked by Claude Opus 5.5, and formalized in Lean with Claude Code. Problem selection, direction and verification decisions were made by the author.

## References

- J. Balogh, A. Kostochka, A. Treglown, On perfect packings in dense graphs, Electron. J. Combin. 20 (2013).
- A. Hajnal, E. Szemerédi, Proof of a conjecture of P. Erdős, in Combinatorial Theory and its Applications (1970).
- H. A. Kierstead, A. V. Kostochka, A short proof of the Hajnal–Szemerédi theorem on equitable colouring, Combin. Probab. Comput. 17 (2008) 265–270.
- M. Li, L.-P. Zhang, The triangle case of the Balogh–Kostochka–Treglown conjecture and a directed extension, arXiv:2612.07708 (2026).
- A. Treglown, A degree sequence Hajnal–Szemerédi theorem, arXiv:1412.1774.
