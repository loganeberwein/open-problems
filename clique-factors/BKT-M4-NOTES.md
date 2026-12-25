# BKT with m = 4: overview

| Result | Status |
|---|---|
| Theorem R at m = 4: Rooted(r,4) ⇒ BKT(r,4), every r ≥ 2 | **Lean** `bkt_four_of_rooted` |
| Rooted(r,4) for r = 1, 2 (certificates) | **Lean** `Cert.rooted1`, `Cert.rooted2` |
| Rooted(r,4) for every r | **Lean** `Cert.rootedFour` |
| **BKT(r,4) for every r ≥ 2**, including BKT(4,4) | **Lean, no hypotheses** `Cert.bkt_four`, `Cert.bkt_four_four` |
| t = 3, m ≥ 5 | partial, `notes/T3-NOTES.md` |

The case r = 3 (all m) is Li and Zhang's theorem, arXiv:2612.07708.

## 1. Rooted form

Let S be an independent set of size r−1 and H = F−S. A *state* with root S is a proper (m−1)-colouring of H with class sizes r+1, r, …, r. Let Z be the set of vertices of H with no neighbour in S. If z ∈ Z and H−z has an equitable (m−1)-colouring, then F is equitable (S∪{z} is the last class). A vertex outside Z loses at least one from its degree. So S enters only through Z, and **no condition on the degrees inside S is needed**.

**Rooted(r,m).** p = m−1. H is a graph on pr+1 vertices, Z a non-empty set of vertices, b(v) a bound with b(x_i) = max(m, 2m−1−i) for distinct vertices x_2,…,x_m and b(v) = m−1 otherwise. Suppose D_H(v) ≤ b(v) for v ∈ Z, D_H(v) ≤ b(v)−1 for v ∉ Z, and H has a proper p-colouring with class sizes r+1, r, …, r. *Then some z ∈ Z has H−z equitably p-colourable.*

In Lean (`Two/Reduction.lean`), for m = 4: `RootedFour α k` with k = r. The graph lives on a vertex set Y of any type α, `Over F Y 3 k n0 d` is the colouring with class sizes k+1, k, k, and `bd4` gives the bounds 5, 4, 4, 3.

**Conjecture (fixed root), as first tested.** Let D(x_i) ≤ max(m, 2m−1−i) for i ≤ m and D ≤ m−1 otherwise. If a state has root S with S ∩ {x_1,…,x_m} = {x_1}, then F has an equitable colouring with a class containing S.
**Conjecture (stronger).** Rooted(r,m) holds for all r, m. It implies the first: the bound on x_1 and the content of S are irrelevant once a state exists and Z ≠ ∅. (In the first form Z ≠ ∅ is automatic, as ΣD(S) ≤ (2m−2)+(r−2)(m−1) = r(m−1) < (m−1)r+1 = |V∖S|.)

Tested range.
- Exhaustive (SAT), all m−1 vertices x_2,…,x_m allowed: m = 3, r = 2,3,4; m = 4, r = 1,2,3,4 (kernel-checked certificates; for m = 4 now proved for every r); (r,m) = (2,5).
- The first form was also exhausted earlier for (2,3),(3,3),(4,3),(2,4),(2,5),(3,4),(4,4).
- Random, no failure: m = 4, r = 3,…,8,10,12, 200000 states each (12 undecided at r = 12); earlier random runs of the first form up to m = 6.
- (3,5) and larger with m ≥ 5: not exhausted. With only x_2, x_3 high (t = 3), (2,5) is exhausted; (3,5) timed out on most placements.
- Control: for m = 4, r = 3 and 4, raising the bound of any one of x_2, x_3, x_4 by one gives counterexamples.

## 2. Theorem R in Lean

`Two/Reduction.lean`, no `sorry`, standard axioms:
- `insertion`: the Insertion lemma.
- `use_rooted`: a root that does not dominate gives an equitable colouring.
- `find_y`: the vertex y that sees only x_i in S.
- `no_root`: induction on the weight 3[x_2∈S] + 2[x_3∈S] + [x_4∈S]. This replaces "|J| least, then index sum largest" and is simpler.
- `fourHigh`: complement form. `bkt_four_of_rooted`: graph form.

m = 3 enters through `threeHigh`.

## 3. Clause-to-graph correspondence in Lean

A certificate is an unsatisfiable *core*: its clauses are a **subset** of the full encoding, not all of it. So the right statement is "every clause of the CNF holds in every counterexample", not "the CNF is exactly the encoding". That is the direction needed.

- Positions 0 … 3k; big class 0…k, second k+1…2k, third 2k+1…3k. Variable 16x+y+1 (x<y) is the pair {x,y}; 17v+1 is "v ∈ Z". (Renumbered from the previous package; the proofs are the same.)
- `Cert/Encode.lean`: `Tag` (four clause types), `ok1`/`okF` (computable check of tags against bit masks), `Cex` (a counterexample laid out on positions), `sat_of_ok` (one case per tag), `holds_of_ok`, `noCex_of`: certificate ⇒ `NoCex k p2 p3 p4`.
- `Cert/Layout.lean`: `rooted_of_noCex`. Every counterexample has a layout with x_2, x_3, x_4 first in their classes, Z meeting the second class, and the class of x_3 not after that of x_4. These were the WLOG steps.
- `Cert/K1`, `K2`: per certificate, `X.raw` (∀ a, ¬ cnf.Holds a), `X.ok` (the tags match, evaluated by the kernel), `X.noCex` (the graph statement).
- `Cert/Small.lean`: Rooted(1,4) and Rooted(2,4).
- `Cert/AllR.lean`: the induction base plus `rootedFour_step`, giving Rooted(r,4) and BKT(r,4).

The 35 old patterns are all covered: a high vertex inside S leaves H, so its pattern is a special case.

### Build
The certificates (17 KB unpacked) are in `lean/certificates.tar.xz`. In `lean/`:

    tar xJf certificates.tar.xz && lake build CliqueFactors.Cert.AllR && lake env lean CertAxiomCheck.lean

The default target does not include `Cert`, so `lake build` alone needs no certificates.

## 4. All r: the Lean proof
`notes/M4-ALL-R-PROOF.md` is formalised: `Two/Balance.lean` (the balancing step), `Two/AllR.lean` (`Cx.lemmaA` is section 1, `Cx.tri` is 2.6, `Cx.final` is sections 3–5, `rootedFour_step` is the induction step for r ≥ 3). The certificates for class sizes 3 and 4 are no longer needed and are not in the repository.

## 5. Theorem R for general m (written proof)

**Insertion lemma** (every m, r). Let F satisfy BKT(r,m). Let T ∋ x_1 be independent, |T| = r−1, z ∉ T with a neighbour in T, and let V∖(T∪{z}) have an equitable (m−1)-colouring. Then T is the root of a state, or F is equitable.
*Proof.* z normal: at most m−2 neighbours outside T, so a free class; add z to it. z = x_j, j < m: at most 2m−2−j neighbours in m−1 classes, so there is a free class or at least j classes with exactly one neighbour of z. These j neighbours are distinct and differ from x_1 and x_j; at most j−2 of them are among x_2,…,x_{j−1}; so one is normal or x_l with l > j. Put z in its place and continue with it (if it has no neighbour in T, F is equitable). The index increases, so this stops. z = x_m: at most m−1 neighbours, so a free class or m−1 unique neighbours, of which at most m−2 are x_2,…,x_{m−1}. ∎

**Theorem R.** Let m = 4 (any r ≥ 2), or r ≤ 4 (any m ≥ 2). If BKT(r,m−1) and Rooted(r,m) hold, then BKT(r,m) holds.
*Proof.* Take a counterexample with fewest edges. D(x_1) ≥ m by Hajnal–Szemerédi. Delete an edge x_1z: the rest is equitable, x_1 and z share a class, and Insertion gives a state whose root S contains x_1. Let J = S ∩ {x_2,…,x_m}. Choose such an S with |J| least, then with the sum of the indices in J largest.
If S does not dominate V∖S, then Z ≠ ∅ and Rooted(r,m) applies (x_1 ∈ S, so H has only x_2,…,x_m as possible high vertices; those lying in S are replaced by arbitrary other labels, which only relaxes the bounds). If J = ∅, S does not dominate by the count in section 1.
So S dominates and J ≠ ∅. Let i_0 = min J. We need y ∉ S, not among x_2,…,x_{i_0−1}, whose only neighbour in S is x_{i_0}. If there is none, at least (m−1)r+1−(i_0−2) vertices have a neighbour in S−x_{i_0}, while ΣD(S−x_{i_0}) ≤ (r−1)(m−1) + E with E = Σ_{j∈J, j≠i_0} max(1, m−j). This is impossible if m > E + i_0 − 2.
 - m = 4: J = {i}: E = 0, i−2 ≤ 2. {2,3},{2,4}: E = 1, i_0−2 = 0. {3,4}: E = 1, i_0−2 = 1. {2,3,4}: E = 2, i_0−2 = 0. Always < 4.
 - r ≤ 4: |J| ≤ r−2 ≤ 2; E ≤ max(1, m−i_0−1), so E+i_0−2 < m.

Put S' = S−x_{i_0}+y; it is independent, contains x_1, |S'| = r−1. Every vertex of V∖(S∪{y}) has a neighbour in S, so its degree drops by at least one, and x_1 is gone: V∖(S∪{y}) satisfies BKT(r,m−1) (x_i takes the place i−1). Colour it. x_{i_0} has the neighbour y in S', and V∖(S'∪{x_{i_0}}) = V∖(S∪{y}), so by Insertion S' is the root of a state. Either |J| went down, or y = x_l with l > i_0 and the index sum went up. Contradiction. ∎

**BKT(4,4)** = `bkt_m_le_three` (m = 3, r = 4) + Rooted(4,4). **BKT(r,4)** = `bkt_m_le_three` (m = 3) + Rooted(r,4).

## 6. Literature (to 25 December 2026)
No earlier proof of two deficient vertices for r ≥ 4, or of the exact conjecture for a fixed n/r with r ≥ 4, was found in arXiv full-text search, the listed papers of Treglown, Kostochka, Kierstead and DeBiasio, and web search. MathSciNet and theses were not searched.
- 1110.3490 (Balogh–Kostochka–Treglown, 2013): the conjecture; r = 2; exact when no vertex of small degree lies in a K_{r+1}.
- 1412.1774 (Treglown, 2016): asymptotic. 1807.10203, 1909.12670: asymptotic H-tiling versions.
- 2612.07708 (Li–Zhang, 4 Dec 2026): r = 3 for all m. This overlaps `bkt_two_deficient` and BKT(r,4) at r = 3; must be cited.
- 2608.12207v2 (Oct 2026): restates the Chvátal-type version as open. 2511.03957: an equitable-colouring degree-sequence conjecture for large n, open there.
- Neighbours that do not imply it: Kierstead–Kostochka 2008 (Ore-type, D(x)+D(y) ≤ 2m−1 on edges; x_1 violates this), 2612.29071 (class sizes under the Ore condition), 2609.18629 (class sizes, maximum degree), 2612.18726 (Chen–Lih–Wu), 2612.15724 (short proof of Hajnal–Szemerédi by a cut potential), 2504.14711 (survey).
