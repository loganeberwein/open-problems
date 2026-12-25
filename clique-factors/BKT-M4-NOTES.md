# BKT(r,4) for every r, the rooted form, and three deficient vertices

Complement form: F on rm vertices, D = degree in F, "equitable" = proper m-colouring with all classes of size r. x_1, x_2, … are the vertices by decreasing D. BKT(r,m) says D(x_i) ≤ max(m, 2m−1−i) for i ≤ m and D ≤ m−1 otherwise. "Normal" = D ≤ m−1.

| Result | Status |
|---|---|
| `bkt_two_deficient` for every r ≥ 2, m ≥ 1, **m = 2 included** (`twoHigh_two`, called in the branch m = 2) | Lean |
| Rooted(r,4), r = 1,2,3,4 (59 CNFs) | UNSAT checked by the Lean kernel; clause-to-graph link checked by `validate.py`, not in Lean |
| Rooted(r,4) for every r (section 3) | written proof + the item above, not in Lean |
| **BKT(r,4) for every r ≥ 2** (section 2) | follows from the lines above and `bkt_m_le_three`; not in Lean, not refereed |
| t = 3, m ≥ 5 | partial (section 4) |

## 1. Rooted form

Let S be an independent set of size r−1 and H = F−S. A *state* with root S is a proper (m−1)-colouring of H with class sizes r+1, r, …, r. Let Z be the set of vertices of H with no neighbour in S. If z ∈ Z and H−z has an equitable (m−1)-colouring, then F is equitable (S∪{z} is the last class). A vertex outside Z loses at least one from its degree. So S enters only through Z, and **no condition on the degrees inside S is needed**.

**Rooted(r,m).** p = m−1. H is a graph on pr+1 vertices, Z a non-empty set of vertices, b(v) a bound with b(x_i) = max(m, 2m−1−i) for distinct vertices x_2,…,x_m and b(v) = m−1 otherwise. Suppose D_H(v) ≤ b(v) for v ∈ Z, D_H(v) ≤ b(v)−1 for v ∉ Z, and H has a proper p-colouring with class sizes r+1, r, …, r. *Then some z ∈ Z has H−z equitably p-colourable.*

Lean form:

    def Rooted (r m : ℕ) : Prop := ∀ (H : SimpleGraph (Fin ((m-1)*r+1))) (Z : Finset _) (x : Fin (m-1) ↪ Fin ((m-1)*r+1)),
      Z.Nonempty →
      (∀ v, D H v + (if v ∈ Z then 0 else 1) ≤ if h : ∃ j, x j = v then max m (2*m-3 - h.choose) else m-1) →
      (∃ c : H.Coloring (Fin (m-1)), ∃ i₀, ∀ i, #(c⁻¹ i) = if i = i₀ then r+1 else r) →
      ∃ z ∈ Z, HasEquitable (H.induce {z}ᶜ) (m-1) r            -- j = i-2

**Conjecture (fixed root), as first tested.** Let D(x_i) ≤ max(m, 2m−1−i) for i ≤ m and D ≤ m−1 otherwise. If a state has root S with S ∩ {x_1,…,x_m} = {x_1}, then F has an equitable colouring with a class containing S.
**Conjecture (stronger).** Rooted(r,m) holds for all r, m. It implies the first: the bound on x_1 and the content of S are irrelevant once a state exists and Z ≠ ∅. (In the first form Z ≠ ∅ is automatic, as ΣD(S) ≤ (2m−2)+(r−2)(m−1) = r(m−1) < (m−1)r+1 = |V∖S|.)

Tested range.
- Exhaustive (SAT), all m−1 vertices x_2,…,x_m allowed: m = 3, r = 2,3,4; m = 4, r = 1,2,3,4 (kernel-checked certificates); (r,m) = (2,5).
- The first form was also exhausted earlier for (2,3),(3,3),(4,3),(2,4),(2,5),(3,4),(4,4).
- Random, no failure: m = 4, r = 3,…,8,10,12, 200000 states each (12 undecided at r = 12); earlier random runs of the first form up to m = 6.
- (3,5) and larger with m ≥ 5: not exhausted.
- Control: for m = 4, r = 3 and 4, raising the bound of any one of x_2, x_3, x_4 by one gives counterexamples.

## 2. BKT(r,4) from Rooted(r,4) and BKT(r,3)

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

### The 35 cases and the certificates
The old run had 35 patterns for (4,4): 14 with S ∩ {x_2,x_3,x_4} = ∅ and 21 with some of them in S. In rooted form a vertex x_i ∈ S leaves H, so its pattern is a special case of any pattern in which a normal vertex carries the label x_i. All 35 follow from the 18 files `r4_m4_*`. x_3 and x_4 have the same bound 4, so only patterns up to exchanging them are listed.

File `r{r}_m4_{abc}`: a, b, c = class of x_2, x_3, x_4, with B = big class X0 = {0..r}, V = X1 = {r+1..2r}, C = X2 = {2r+1..3r}. x_i is the first unused vertex of its class. WLOG used:
1. If Z meets X0, remove such a z: H−z is equitable. So Z meets X1 or X2; swap names so that Z meets X1.
2. Vertices inside a class are interchangeable; swap x_3 and x_4 if needed.

Old pattern → file: replace every S by any class that still has a free vertex; rename so that some z ∈ Z lies in V; order the last two letters.

Variables: one per pair in different classes (`e`), one per vertex (`z`: v ∈ Z). Clauses (tags in the `.json`):
- `d` v, T (|T| = b(v)): z_v ∨ some pair vt, t ∈ T, is a non-edge.  `D` v, T (|T| = b(v)+1): some pair vt is a non-edge.
- `Z`: some v ∈ X1 is in Z.
- `p` v, partition of V(H)−v into three r-sets: v ∉ Z or some edge lies inside a part. True in a counterexample.

`validate.py` re-derives this from the raw CNFs without the generator: 71229 clauses, every placement present. `KernelLrat.lean` (core Lean, no Mathlib) turns each LRAT line into a theorem; `lrat_unsat name "f.cnf" "f.lrat"` gives `name : ∀ a, ¬ name.cnf.Holds a` with axioms propext, Classical.choice, Quot.sound. All 59 pass (`kernel.log`; largest file 211 s and 4.6 GB, total about 20 minutes of CPU).

To finish in Lean: (i) from a counterexample to Rooted(r,4) define a : ℕ → Bool by the variable list and prove `cnf.Holds a`, one lemma per tag; (ii) the two WLOG steps; (iii) Insertion and Theorem R; (iv) section 3 for all r.

## 3. Rooted(r,4) for every r

Suppose it fails and take r least; r ≥ 5 by the certificates. Classes X0 (r+1), V, X2 (r), v_0 ∈ Z∩V. Class i *reaches* class j if some vertex of i has no neighbour in j; a class is *accessible* if a path leads from it to a class meeting Z, equivalently to S. If X0 is accessible, shift along the path and we are done.

**(T) Removal.** H has no triangle xyz, disjoint from Z, all three normal, that is a component. Otherwise it meets each class once; delete it, and use Rooted(r−1,4) (v_0 is still there) and put it back.

**Lemma A.** At most one class of size r is accessible, so exactly V, and B = X0∪X2 satisfies: B∩Z = ∅ and every y ∈ B has a neighbour in V.
*Proof.* Let both size-r classes X, Y be accessible, B = X0. Each y ∈ X0 is outside Z and has neighbours in X and Y. z is *solo* for y if z is the only neighbour of y in the class of z. *Excess* of y: neighbours in X∪Y minus 2; it is ≤ 2, 1, 1 for x_2, x_3, x_4 and 0 for normal y, so normal y are solo on both sides.
 *Star:* X and Y both meet Z. If z ∈ X is solo for y then z ∉ Z (else y → X, remove z) and z has a neighbour in Y (else y → X, z → Y, remove a vertex of Z∩Y). If z has exactly two neighbours in X0, both solo, exchange z for both: the big class becomes X−z+y+y', which still meets Z. So a normal solo z has one neighbour in X0, and x_3, x_4 are solo for at most one vertex. Let X be a class without x_2. The r+1 vertices of X0 are solo to at most one-to-one vertices of X∖Z, so if β of them are not solo in X, at most β−1 vertices of X are not solo; as Z∩X ≠ ∅, β ≥ 2. The non-solo ones are high. If neither class contains x_2: total excess ≤ 4 forces (2,2) (β = 3 on one side leaves ≤ 1 for the other); then all high vertices involved are in X0, X and Y are normal, x_2 has two neighbours in X, both non-solo (a normal solo vertex sees only its own y), but only β−1 = 1 is available. If x_2 ∈ X: apply this to Y; β ≥ 2 forces x_3, x_4 ∈ X0, Y normal, and the same contradiction.
 *Chain:* U meets Z, W does not, W reaches U. In W the same holds: a solo z has a neighbour in U and is outside Z. If x_2 ∉ W: the vertices v_1 of W without neighbour in U are not solo (y → W, v_1 → U, shift), so β ≥ 2, each non-solo y needs two non-solo neighbours in W, so β = 3 and exactly two non-solo vertices in W, both adjacent to x_2, x_3, x_4, all normal and outside Z: degree 3 > 2. So x_2 ∈ W. In U: a solo z is outside Z; if it has no neighbour in W then its y is adjacent to every v_1 (else z → W, v_1 and y → U, shift). Such y is not solo in W, so y ∈ {x_3,x_4}. Hence every z ∈ U is solo for at most one y (two would be x_3 and x_4 as its only neighbours: exchange z for both). U∩Z ≠ ∅ is not solo, so x_3, x_4 ∈ X0 are non-solo in U; their excess is used up, so they are solo in W, no solo z ∈ U lacks a neighbour in W, every solo z ∈ U sees only its y, and x_3 has only one possible neighbour in U. ∎
(Check: `lemA.py`, no surviving state for r = 2,…,7 using only the moves above; raising the bound of x_4 leaves survivors.)

**Structure of B.** y ∈ B has a neighbour in S and one in V. So e(y) ≤ 1 for normal y, e(x_2) ≤ 3, e(x_3), e(x_4) ≤ 2 (e = degree in B). y is *good* if B−y has an equitable 2-colouring. Every y ∈ X0 is good. If x_2 ∉ B every normal y ∈ B is good; if x_2 is the only high vertex of B at most one normal y is bad; otherwise at most two. *Proof.* A normal y ∈ X2 with a normal partner frees that partner, which moves over. For the rest only the components containing high vertices and the isolated vertices matter: finite list, `badlist.py`. ∎

**Moves.** N(z) = neighbours of z in B, value(z) = |N(z)| + number of y for which z is solo.
 (M0) z ∈ Z∩V is solo for no good y (y → V, remove z).
 (M1) z ∈ V∖Z solo for y_1 ≁ y_2, y_1 good: colour B−y_1 in two r-classes. If z has no neighbour in one of them put it there; y_2 has no neighbour in V' = V−z+y_1, so another class is accessible, against Lemma A.
 (M2) As M1, but one class contains exactly one neighbour c of z. Put z there. If c has no neighbour in V', V'+c is the big class and meets Z: done. If c is normal, c ≠ y_2 and c has a neighbour in V', then c has degree 2, all used, so c moves to the other class; y_2 again gives a second accessible class.

**Values.**
 - normal z ∈ Z: ≤ 3 + (bad vertices it is solo for).
 - normal z ∉ Z: |N| ≤ 2. Value 4 means N = {y,y'} both solo. If y ≁ y' and one is good, M1 applies. If y ~ y' are normal, (T) applies. So value ≤ 3 unless {y,y'} contains a high vertex or two bad ones.
 - x_3, x_4 ∉ Z: |N| ≤ 3. If solo for y_1 ≁ y_2 with y_1 good and |N| ≤ 3, the ≤ 2 others share a class (M1) or y_2 is alone in its class (M2). So the solo set is a clique in the bipartite graph F[B], ≤ 2, value ≤ 5, unless all non-adjacent solo pairs are bad.
 - x_2 ∉ Z: |N| ≤ 4. If solo for good y_1 ≁ y_2 the other three split 3|0 (M1) or 1|2 (M2, if the single one is normal). So if N has no high vertex, value ≤ 6. If N contains a high vertex: value ≤ 8, and ≤ 7 when B has only one high vertex h: value 8 means N = {h,y_1,y_2,y_3} all solo; h has at most two neighbours, take y_j ≁ h, and M1/M2 apply with h in the role of y_2 (or of c).
 - x_2 ∈ Z: ≤ 5 + bad; x_3, x_4 ∈ Z: ≤ 4 + bad.
(Check: `valuelemma.py`, all graphs on B for r = 3, 4, 5, no failure.)

**Count.** Σ_{z∈V} value(z) = Σ_{y∈B} (n_V(y) + [n_V(y) = 1]) ≥ 2|B| = 4r+2. The upper bound is 3r + (excess of the high vertices in V) + (charges), a charge being a high or bad normal y ∈ B solo for a vertex not already counted; each y is charged once. So r+2 ≤ :

| high vertices in B | bound |
|---|---|
| none | 3+2+2 = 7 |
| x_2 | 2+2 +1 (x_2) +1 (bad) = 6 |
| x_3 (or x_4) | not in N(x_2): 3+2+1 = 6. In N(x_2), not solo: 4+2 = 6. Solo for x_2: 4+2 = 6 |
| x_2 and x_3 (or x_4) | 2 +2 +2 = 6 |
| x_3 and x_4 | N(x_2) avoids both: 3+2 = 5. Otherwise 5+1 = 6 |
| all | 3+2 = 5 |

So r ≤ 4 except in the first row, where r = 5 needs equality everywhere: V = {x_2,x_3,x_4,v_0,w}; each x_i carries a pendant triangle; every other vertex of B joins two vertices of V, or is a leaf at w; N-values x_2: 2, x_3: 1, x_4: 1, v_0: 3, w: 3 (w ∈ Z) or 1. That is 16 graphs and each has the required z (`r5special.py`). Contradiction. ∎
(Check: `arith4.py` feeds the value bounds to CP-SAT; for x_2 ∈ V, r = 5,…,9, every placement is infeasible at once except all-in-V at r = 5.)

## 4. Three deficient vertices, every m

What the second potential turned out to be: not sideways exchanges but **r itself**. A component K_{m−1} of H, normal and outside Z, meets every class once and can be removed. In a minimal counterexample this lowers the value of every normal vertex of V by one, which is far more than the one unit missing at t = 3.

**Reduction** (every r, m ≥ 4). For t = 3, J ⊆ {x_2,x_3}, so the proof of Theorem R works for every r with `bkt_two_deficient` in place of BKT(r,m−1): BKT with three deficient vertices for (r,m) follows from Rooted(r,m) with only x_2, x_3 high.

**Proposition.** t = 3, m ≥ 4, q = m−2. In a counterexample to this rooted statement with r least, consider a state with exactly one accessible class V of size r in H, chosen with the number of accessible classes maximum. If x_2, x_3 ∈ V, then r ≤ m−1.
*Proof.* B is normal with e ≤ q−1, so every B−y is equitably q-colourable (Hajnal–Szemerédi). Values: z ∈ Z normal ≤ q+1. z ∉ Z normal: |N| ≤ q and the solo set is a clique (M1); value 2q would give a component K_{m−1}, so ≤ 2q−1. x_2 ∉ Z: |N| ≤ 2q; if solo for y_1 ≁ y_2, the ≤ 2q−1 others leave a class with at most one neighbour c, and M1/M2 apply (c normal, with a neighbour in V' and x_2, has at most q−2 further neighbours and q−1 other classes). So its solo set is a clique, ≤ q, value ≤ 3q. x_3 ∉ Z: ≤ 3q−1. If x_2 or x_3 lies in Z its value is ≤ 2q+1 resp. 2q. Hence 2(qr+1) ≤ 3q + (3q−1) + (q+1) + (r−3)(2q−1), i.e. r ≤ q+1. (With no normal vertex of Z in V the bound is smaller.) ∎

So the obstruction reported before (Σ(q+2−i) ≤ q fails for {2,3}) disappears for r ≥ m. Still open for t = 3, m ≥ 5:
 (a) both in V, a = 2, r ≤ m−1: for each m finitely many graphs;
 (b) a = 2 with x_2 or x_3 in B: the plain count gives 2qr+1 or 2qr against 2qr+2, but vertices y with B−y not colourable have to be controlled (as in `exceptional`);
 (c) at least two accessible classes of size r in H (Theorem E covers one unrestricted vertex, not two). Lemma A is the case m = 4.

## 5. Literature (to 25 December 2026)
No earlier proof of two deficient vertices for r ≥ 4, or of the exact conjecture for a fixed n/r with r ≥ 4, was found in arXiv full-text search, the listed papers of Treglown, Kostochka, Kierstead and DeBiasio, and web search. MathSciNet and theses were not searched.
- 1110.3490 (Balogh–Kostochka–Treglown, 2013): the conjecture; r = 2; exact when no vertex of small degree lies in a K_{r+1}.
- 1412.1774 (Treglown, 2016): asymptotic. 1807.10203, 1909.12670: asymptotic H-tiling versions.
- 2612.07708 (Li–Zhang, 4 Dec 2026): r = 3 for all m. This overlaps `bkt_two_deficient` and BKT(r,4) at r = 3; must be cited.
- 2608.12207v2 (Oct 2026): restates the Chvátal-type version as open. 2511.03957: an equitable-colouring degree-sequence conjecture for large n, open there.
- Neighbours that do not imply it: Kierstead–Kostochka 2008 (Ore-type, D(x)+D(y) ≤ 2m−1 on edges; x_1 violates this), 2612.29071 (class sizes under the Ore condition), 2609.18629 (class sizes, maximum degree), 2612.18726 (Chen–Lih–Wu), 2612.15724 (short proof of Hajnal–Szemerédi by a cut potential), 2504.14711 (survey).
