# Working notes: random greedy and reducibility for c₅ = 3/16

**Unrefereed working notes.** They are not part of the paper. Neither c₅ = 3/16 nor
q(5) = 12/65 is proved.

- [greedy.md](greedy.md): random greedy as a global step. Each item carries its own mark
  (PROVED, COMPUTED or OPEN). PROVED there does not mean checked in Lean.
- [c5_reducibility.md](c5_reducibility.md): reducibility lemmas.
- [scripts/exacttree.py](scripts/exacttree.py): the exact rational tree values quoted in
  greedy.md. Other scripts and data files named in the working package are not included.

## Checked in Lean

[`../lean/Hypergraph5/Greedy5.lean`](../lean/Hypergraph5/Greedy5.lean) proves:

- Lemma G1 (a) and (b), and that the rejected vertices of any odd truncation bound τ;
- the reduction to maximum degree 4;
- every maximal independent set of F and of F′ has 7 vertices;
- the Hall criterion for a transport rule, **assuming every vertex lies on an edge**. The notes
  omit this hypothesis, and it is needed: an isolated vertex with s ≥ 0 satisfies the Hall
  condition but has no weights summing to 1;
- the universal rejection bound, with the values 1/5 (degree 1) and 13/45 (degree 2);
- the tree formula for p₃ with all degrees equal at each distance, and its monotonicity.
  The mixed-degree product version is not formalised.

The numerical tables, the Monte Carlo and exact dynamic-programming results, Lemma G1 (c),
Lemma G2 and Conjecture G are not checked in Lean.
