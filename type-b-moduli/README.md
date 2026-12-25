# Real-rootedness for the type B analogue of the moduli space M(0,n+1)

**Author:** Logan Eberwein, Independent Researcher, ORCID
[0009-0004-5650-9313](https://orcid.org/0009-0004-5650-9313)

Proof of Conjecture 4.13 of Ferroni, Pagaria and Vecchi (arXiv:2603.01956v3): for n ≥ 2 the
Poincaré polynomial B_n has n − 1 simple negative roots, strictly interlaced with those of B_{n+1};
its coefficients are ultra-log-concave.

- Paper: [`../papers/type-b-moduli/paper.pdf`](../papers/type-b-moduli/paper.pdf)
- Lean: [`lean/`](lean/) — `TypeB.conjecture_4_13`, `TypeB.B_splits`, `TypeB.B_ultraLogConcave`,
  `TypeB.newton`

## Verification

B_n is defined in Lean by the published recursion. Lean 4.37.1, Mathlib v4.37.1; no `sorry`,
added axiom or `native_decide`; axioms used: `propext`, `Classical.choice`, `Quot.sound`.

```
cd lean
lake exe cache get
lake build
```

**AI use:** The proofs were found with Claude Opus 5.6 (Anthropic) and formalized in Lean with Claude Code; the text was drafted with Claude Sonnet 5.6. Problem selection, direction and all verification decisions are the author's. Claude is not an author.
