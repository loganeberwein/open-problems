# Clique factors: the Balogh–Kostochka–Treglown conjecture for two deficient vertices and for m ≤ 3

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313

## Results

The headline results:

- **Two deficient vertices, every r ≥ 2 and m ≥ 1:** BKT(r,m) and d₃ ≥ (r−1)m give a K_r-factor (`bkt_two_deficient`).
- **The conjecture for m ≤ 3, every r ≥ 2** (`bkt_m_le_three`).
- **The conjecture for m = 4, every r ≥ 2** (`Cert.bkt_four`; r = 3 is also Li–Zhang, arXiv:2612.07708). This is not yet in the paper; see [BKT-M4-NOTES.md](BKT-M4-NOTES.md).

The complement form behind them is `twoHigh` (D(u) ≤ 2m−2, D(w) ≤ 2m−3, all other degrees ≤ m−1 give an equitable colouring). See also [TWO-DEFICIENT-NOTES.md](TWO-DEFICIENT-NOTES.md), whose section 5 is not part of the verified results.

[notes/](notes/README.md) holds unrefereed written proofs that go further (three deficient vertices). They are not among the results of this folder.

Theorem numbers below are those of the [paper](../papers/clique-factors/paper.pdf). Lean names are in the namespace `CliqueFactors`.

| Paper | Statement | Lean |
|---|---|---|
| Theorem 3.1 (A) | F on km vertices; S independent of size k−1, x outside S; F−(S∪{x}) has an equitable (m−1)-colouring with classes of size k; every vertex outside S has degree at most m−1; the degrees in S sum to at most k(m−1); the Hajnal–Szemerédi statement holds for fewer colours. Then F has an equitable m-colouring with classes of size k | `theorem_A` |
| Theorem 3.2 (Hajnal–Szemerédi) | maximum degree at most m−1 on km vertices gives an equitable m-colouring with classes of size k; minimum degree at least (k−1)m gives a K_k-factor; maximum degree at most Δ gives an equitable (Δ+1)-colouring | `hajnal_szemeredi_complement`, `hajnal_szemeredi_cliqueFactor`, `hajnal_szemeredi_equitable` |
| Theorem 4.1 | F on rm vertices, one vertex of degree at most 2m−2, all others at most m−1: equitable m-colouring with classes of size r | `theorem_B_aux` |
| Theorem 4.2 (B) | r ≥ 2: a graph on rm vertices with d₁ ≥ (r−2)m+1 and d₂ ≥ (r−1)m has a K_r-factor | `theorem_B` |
| Theorem 5.1, Remark 5.2 | for r = 4 and m ≥ 2 the bound d₁ ≥ 2m+1 cannot be lowered; at m = 1 it can | `sharpness`, `sharp_degree_B_one`, `m_one_factor` |
| Proposition 5.3 | sharpness at each single index of BKT(4,m) | `sharpness_index` |
| Proposition 5.4 | the join examples, including K_{m+1,m,m,m−1} | `sharpness_join`, `sharpness_multipartite` |
| Theorem 6.1 (D) | BKT(4,2) on 8 vertices gives a K₄-factor | `m_two` |
| Theorem 7.1 (r = 3, Li–Zhang) | BKT(3,m) on 3m vertices gives a triangle factor | `liZhang_r3` |
| Theorem 8.1 (C) | BKT(4,m) with an independent set of size m gives a K₄-factor | `theorem_C_unconditional` |

Theorem B is the case of the Balogh–Kostochka–Treglown conjecture (Electron. J. Combin. 2013, Conjecture 7) in which at most one vertex has degree below (r−1)m; `bkt_two_deficient` extends it to two such vertices. For r = 2 it follows from Chvátal's theorem and for r = 3 from Li–Zhang (arXiv:2612.07708); for r ≥ 4 we found no prior result implying it. The conjecture for m ≥ 5 is not settled here.

We found no earlier formalization of the Hajnal–Szemerédi theorem in Lean, Isabelle or Coq; Mathlib v4.37.1 lists only its title.

## A conditional step for general m (not a result about BKT by itself)

`AllM.a_one_impossible` (in `lean/CliqueFactors/AllM/`) says that, for every m ≥ 5, a counterexample to the rooted statement cannot have only one accessible class in every state. It is **conditional** on three hypotheses that are not proved here:

- BKT(·, m−1),
- BKT(·, m−2),
- the rooted statement for classes of size r−1.

An induction on m and r is meant to discharge them. That induction is not finished, so the theorem proves no new case of the conjecture. In the Lean statement `n` is m−1, `k` is r, the first two hypotheses are `BKTq α n` and `BKTq α (n - 1)`, and the third is `Rooted F Z H ι n (k - 1)`.

## Paper statements and Lean statements

[`lean/Statement.lean`](lean/Statement.lean) restates the definitions and these theorems.
A K_r-factor is `HasCliqueFactor G r`; an equitable m-colouring with classes of size k is
`HasEquitable F m k`; the degree condition is `BKT G r m e`, with `e` an ordering by degree.

| Paper | Lean statement | Difference |
|---|---|---|
| two deficient vertices: BKT(r,m) and d₃ ≥ (r−1)m give a K_r-factor | `bkt_two_deficient` | none |
| the conjecture for m ≤ 3, every r ≥ 2 | `bkt_m_le_three` | none |
| 3.1 (A): F on km vertices, S independent of size k−1, x ∉ S, F−(S∪{x}) equitably (m−1)-colourable, d(v) ≤ m−1 off S, Σ_S d ≤ k(m−1), and Hajnal–Szemerédi for fewer colours. Then F is equitably m-colourable | `theorem_A` | **Lean is stronger:** it has no Hajnal–Szemerédi hypothesis |
| 3.2 (Hajnal–Szemerédi), three forms | `hajnal_szemeredi_complement`, `..._cliqueFactor`, `..._equitable` | none |
| 4.2 (B): r ≥ 2, d₁ ≥ (r−2)m+1 and d₂ ≥ (r−1)m give a K_r-factor | `theorem_B` | none |
| 5.1: for m ≥ 2 there is a graph on 4m vertices, one of degree 2m, the rest at least 3m, with no K₄-factor | `sharpness` | none; Lean names the graph |
| 6.1 (D): BKT(4,2) on 8 vertices gives a K₄-factor | `m_two` | none |
| 7.1 (Li–Zhang): BKT(3,m) on 3m vertices gives a triangle factor | `liZhang_r3` | none |
| 8.1 (C): BKT(4,m) with an independent set of size m gives a K₄-factor | `theorem_C_unconditional` | none |

`Statement.lean` does not restate Theorem 4.1 (`theorem_B_aux`), Remark 5.2 or Propositions 5.3
and 5.4; they are proved in the project under the names listed above.

## Verification

Everything above is formalized in `lean/` (Lean 4.37.1, Mathlib v4.37.1). `lake build` succeeds with no `sorry`, `admit`, new axiom, `unsafe` or `native_decide`; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/axioms.txt`).

```
cd lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The m = 4 result also needs two small sets of SAT certificates, checked by the Lean kernel (not part of the default target):

```
cd lean
tar xJf certificates.tar.xz
lake build CliqueFactors.Cert.AllR
lake env lean CertAxiomCheck.lean
```

## AI use

The proofs were found with Claude Opus 5.6 and checked with Claude Opus 5.5 (Anthropic), and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet 5.6. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

The proof of Theorem A adapts the method of Kierstead and Kostochka; the proof of Theorem 7.1 is Li and Zhang's.

## References

- J. Balogh, A. Kostochka, A. Treglown, On perfect packings in dense graphs, Electron. J. Combin. 20 (2013).
- A. Hajnal, E. Szemerédi, Proof of a conjecture of P. Erdős, in Combinatorial Theory and its Applications (1970).
- H. A. Kierstead, A. V. Kostochka, A short proof of the Hajnal–Szemerédi theorem on equitable colouring, Combin. Probab. Comput. 17 (2008) 265–270.
- M. Li, L.-P. Zhang, The triangle case of the Balogh–Kostochka–Treglown conjecture and a directed extension, arXiv:2612.07708 (2026).
- A. Treglown, A degree sequence Hajnal–Szemerédi theorem, arXiv:1412.1774.
