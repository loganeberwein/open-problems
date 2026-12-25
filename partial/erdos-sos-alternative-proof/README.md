# A weighted vertex form of the Erdős–Sós theorem

**Label: [Proved], checked in Lean.** The theorem is not new and this is not a priority claim. It is a second induction statement for a problem that was already solved.

**Novelty of Claim W: possibly new, not a priority claim.** The weighted inequality below was not found in the published proofs that were checked, but the original GPT-6 Astra write-up and H. Wu's manuscript were not available to check.

**Status of the problem.** The Erdős–Sós conjecture was first proved by GPT-6 Astra (FrontierMath Erdős, September 2026) and formalised in Lean by T. Adamczewski ([tadamcz/erdos548](https://github.com/tadamcz/erdos548)). Riordan and Scott then gave a short version of that proof ([arXiv:2609.15893](https://arxiv.org/abs/2609.15893)). The argument here was found with Claude in December 2026, after those proofs were public and with the Riordan–Scott outline in view. It is not independent of them.

## What is proved

G is a finite simple graph on n vertices, d(v) is the degree of v, and T is a tree with a root z.

| Label | Statement | Lean name |
|---|---|---|
| [Proved] (Lean) | **Erdős–Sós.** If e(G) > (k − 2)n/2, then G contains every tree on k vertices. | `erdos_sos` |
| [Proved] (Lean) | The same for trees with k **edges**: average degree > k − 1 suffices. | `erdos_sos_averageDegree` |
| [Proved] (Lean) | **Claim W.** Σ_v (d(v) + 1) · hit_v(T, z) ≤ (\|T\| − 1) · n², for every G, T and z. | `weighted_failure_bound_tree` |
| [Proved] (Lean) | W implies the Riordan–Scott jumping-edge bound (their Theorem 7). | `non_jumping_bound` |
| [Proved] (by hand) | hit_v(T, z) = n · P(v fails) for a uniformly random ordering, so W reads Σ_v (d(v) + 1) · P(v fails) ≤ (\|T\| − 1) · n. Not needed for the theorem. | not formalised |
| [Computed] | W is strictly stronger than the Riordan–Scott bound in most small cases (2,434,830 of the 2,469,200 cases with n = 8 and \|T\| ≤ 8). | |

**Off-by-one warning.** "Average degree > k − 2 implies every tree with k *edges*" is false. K_k has average degree k − 1 and only k vertices (`off_by_one_fails` in `lean/AxiomCheck.lean`).

## Proof (no random orderings)

For a finite set X with N elements and a family P of subsets closed under supersets, let

  hit(X, P) = Σ_{Y ⊆ X, Y ∉ P} 1 / C(N, |Y|).

This is the expected first time a random ordering of X reveals a member of P (N + 1 if never). For a vertex v, X = V ∖ {v} and P is the family of sets Y such that T embeds in Y ∪ {v} with z ↦ v.

**Lemma G (gluing).** If P ∘ Q is the family of sets containing disjoint members of P and Q, then hit(P ∘ Q) ≤ hit(P) + hit(Q). *Proof.* Induct on |X|. If ∅ ∈ Q this is monotonicity. Otherwise reveal the first element x: hit(X, R) = [∅ ∉ R] + avg_x hit(X∖x, R/x), and (P ∘ Q)/x contains P ∘ (Q/x). Apply induction, then avg_x hit(X∖x, P) ≤ hit(X, P). ∎

For v ∈ X put del(v) = Σ_{Z ⊆ X∖v, Z ∉ P} (1/C(N, |Z|) + 1/C(N, |Z| + 1)).

**Lemma A.** For A ⊆ X, Σ_{v ∈ A} del(v) ≤ (|A| + 1) · hit(X, P). *Proof.* Pairing Z with Z ∪ {v} gives del(v) ≥ hit for each v. Since (N − z)/C(N, z + 1) = (z + 1)/C(N, z), summing over all of X gives Σ_{v ∈ X} del(v) ≤ (N + 1) · hit. Subtract the N − |A| terms outside A. ∎

**Lemma B.** For v ∈ X and M ⊆ X∖v with |M| = m, Σ_{Z ⊆ X∖v, Z ∉ P} (m + 2) / ((|Z ∩ M| + 1) · C(N, |Z| + 1)) ≤ del(v). *Proof.* Put c(Y) = 1/((|Y ∩ M| + 1) · C(N, |Y| + 1)). For each Y, the left summand minus the right summand equals exactly Σ_{x ∈ Y∖M} c(Y∖x) − Σ_{x ∉ Y ∪ M} c(Y). Summed over Y ∉ P the terms cancel, except −c(Y) on pairs with Y ∉ P and Y ∪ {x} ∈ P. ∎

**Lemma P (planting).** Joining a new root to the old root of T₀ raises Σ_v (d(v) + 1) · hit_v by at most n². *Proof.* Let v pick a uniformly random neighbour in Y. The event "no neighbour in Y" contributes exactly n per vertex. For the rest, exchange v with the picked neighbour u, then apply Lemma B with M = N(v)∖u and Lemma A with A = N(u). ∎

A one-vertex tree has hit = 0, and every rooted tree is built by gluing and planting, so W follows by induction. If T does not embed in G, every hit_v equals n, so W gives (2e + n) · n ≤ (k − 1) · n². ∎

## Referee report on the previous version of this note

- **No step was false.** The weakest step was the proof of Lemma A, steps 3(ii) to 5 (a case analysis on where the stop falls between slots). It is correct, but steps 4 and 5 silently used the boundary cases r* = 0 and r* = a + 1. The proof above replaces it. Lemma B's slot argument is replaced by an exact identity, and Lemma G's optional stopping by induction.
- **Withdrawn or corrected claims:** the first proof was credited to Riordan–Scott, but it is GPT-6 Astra's; "much shorter" is dropped, since the Riordan–Scott argument is about a page; "no literature lookup" contradicted "with its outline in view" and is dropped.
- **Equality on cliques** holds for |T| ≤ n + 1, not for all T.

## Checks [Computed]

Exact arithmetic, no violations. Code in `checks/`.

- `graphs.c`: every graph on n ≤ 7 vertices with every rooted tree on ≤ 7 vertices, and every graph on 8 vertices with every rooted tree on ≤ 8 (2,575,620 cases of W). Also Lemma G per vertex, Lemma P, and the per-vertex inequality inside Lemma P.
- `families.py`: Lemmas A and B for **every** up-closed family, all N ≤ 40 and all parameters. The extremal family can be taken symmetric, which reduces each case to a small exact optimisation.
- `glue.c`: Lemma G for every pair of up-closed families on N ≤ 5 points (28,739,571 unordered pairs at N = 5).
- `literal.py`: W by enumerating orderings (n ≤ 5, trees ≤ 5), and the old per-configuration claims for N ≤ 4.
- Deliberately falsified versions of W, A, B and G were all caught.

## Lean

Everything marked (Lean) above is formalized in `lean/` (Lean 4.37.1, Mathlib v4.37.1). `lake build` succeeds with no `sorry`, `admit`, new axiom, `unsafe` or `native_decide`; every theorem depends only on `propext`, `Classical.choice` and `Quot.sound` (see `lean/axioms.txt`).

```
cd partial/erdos-sos-alternative-proof/lean
lake exe cache get
lake build
lake env lean AxiomCheck.lean
```

The last command should reproduce `axioms.txt`. `lake env leanchecker ErdosSos` replays the compiled proofs through the Lean kernel and should print nothing.

## AI use

The proof was found and checked with Claude (Anthropic) and formalized in Lean with Claude; the text was drafted with Claude. Problem selection, direction and all verification decisions are the author's. Claude is not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
