# Real-rootedness for the type B analogue of the moduli space M(0,n+1)

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

Proof of Conjecture 4.13 of Ferroni, Pagaria and Vecchi (arXiv:2603.01956v3): for n ≥ 2 the
Poincaré polynomial B_n has n − 1 simple negative roots, strictly interlaced with those of B_{n+1};
its coefficients are ultra-log-concave.

- Paper: [`../papers/type-b-moduli/paper.pdf`](../papers/type-b-moduli/paper.pdf)
- Lean: [`lean/`](lean/) — `TypeB.conjecture_4_13`, `TypeB.B_splits`, `TypeB.B_ultraLogConcave`,
  `TypeB.newton`

## Paper statements and Lean statements

[`lean/Statement.lean`](lean/Statement.lean) restates the two recursions and these theorems.

| Paper | Lean statement | Difference |
|---|---|---|
| 1.1: for n ≥ 2, B_n has n−1 simple negative roots, strictly interlacing the n negative roots of B_{n+1} | `conjecture_4_13` | **Lean is slightly stronger:** it writes B_n = ∏(x − τ_i), so also says B_n is monic |
| 1.2: the coefficients of B_n are positive and ultra-log-concave | `B_ultraLogConcave` | none |
| (real-rootedness, the conjecture of Ferroni, Pagaria and Vecchi) | `B_splits`, for every n | none |

What is **not** formalized: that B_n, defined by the recursion, is the Poincaré polynomial of the
type B moduli space. That is Theorem 4.11 of Ferroni, Pagaria and Vecchi, cited by the paper, so the
statement about even Betti numbers rests on it.

## Verification

B_n is defined in Lean by the published recursion. Lean 4.37.1, Mathlib v4.37.1; no `sorry`,
added axiom or `native_decide`; axioms used: `propext`, `Classical.choice`, `Quot.sound`.

```
cd lean
lake exe cache get
lake build
```

**AI use:** The proofs were found with Claude Opus 5.6 (Anthropic) and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet 5.6. Problem selection, direction and all verification decisions are the author's. Claude is not an author.
