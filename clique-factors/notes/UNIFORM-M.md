# Statements for all m at once

Notation as in `M6-REDUCTION.md`: Rooted_m(r,m), high vertices x_2,…,x_m, d⁺(x_i) ≤ D_i = max(m,2m−1−i), normal d⁺ ≤ m−1; a accessible classes of size r, b = m−1−a. Induction hypothesis: BKT(·,m′) for all m′ < m and any number of deficient vertices; r least for m; then |Z| least, then most edges. Written proofs; not refereed, not in Lean.
Outlet: as in `M5-ALL-R-PROOF.md` §0.

## U1. Theorem. For m ≥ 5 and r ≥ 2 no counterexample has a = 1.
Here a = 1 means that the largest number of accessible classes over all states is 1. b = m−2 ≥ 3, V is the accessible class, Z ⊆ V (a class that meets Z is accessible, and X_0∩Z = ∅). J = set of indices of the high vertices in V; t = min J.
**F1.** *|Z| ≥ 2.* If Z = {z}: H−z has degrees ≤ 2m−2−i for x_i (as (i−1)-st vertex; allowed 2(m−1)−1−(i−1)), ≤ m−1 for x_m, ≤ m−2 for normal vertices. BKT(r,m−1): finish.
**F2.** *Z contains a normal vertex, or x_{m−1}, or x_m.* Otherwise let j be the least index in Z and delete x_j. For i < j, x_i ∉ Z is as in F1. For i > j, x_i is the (i−2)-nd vertex, allowed 2m−1−i ≥ d⁺(x_i). x_{m−1}, x_m ∉ Z have degree ≤ m−1. BKT(r,m−1): finish.
**U1.1 Choice of the state.** Among all states choose t least (t = ∞ if J = ∅); then the weight of the high vertices in V least (more weight for smaller index).
**U1.2.** *n(x_k) ≥ 2 for every k < t, and every y ∈ B is good.* Goodness: B−y has high vertices x_i with e(x_i) ≤ 2b+2−i−n(x_i), e(x_m) ≤ b+1−n(x_m), normal e ≤ b−1. If n(x_i) ≥ 2 for i < t: for i < t the position is ≤ i−1, allowed 2b−i; for i > t it is ≤ i−2, allowed 2b+1−i. So BKT(r,b) applies. First claim: let k < t be least with n(x_k) = 1, z its neighbour in V. B−x_k satisfies the same bounds (x_k is missing now), so x_k is good, z ∉ Z, and by the Insertion Lemma 2.1 (x_k is missing) z can be inserted into B−x_k. The new state has x_k in V: t was not least.
**U1.3.** *If j ∈ J, j > t, x_j ∉ Z, then S_{x_j} contains only high x_k with t < k < j. So |S_{x_j}| ≤ j−t−1.* Let y ∈ S_{x_j} be normal or of larger index. y is good. Insert x_j into B−y (x_t is missing: 2.1); a replaced vertex that misses V−x_j+y finishes. t is unchanged, the weight is smaller. Contradiction. x_k with k < t is not solo (U1.2).
**U1.4.** *Normal z ∈ V∖Z: |S_z| ≤ b−1. If |J| ≥ 2 and x_t ∉ Z: |S_{x_t}| ≤ b−1. z ∈ Z: S_z = ∅.* S_z is a clique: if y_1 ≁ y_2, exchange z and y_1 (z normal: a free class; z = x_t: 2.1, another high vertex is missing); y_2 misses the new class: a ≥ 2. If |S_z| = b, K = S_z∪{z} is a K_{m−1}; x_i ∈ K has ≥ i−1 free colours, x_m ≥ b, normal vertices m−1, and not all of x_2,…,x_m are in K: Lemma K.
**U1.5 Count.** ex(z) = N(z)+|S_z|−(2b−1), r+2 ≤ Σ_{z∈V}ex(z).
 – normal z ∉ Z: ≤ 0; normal z ∈ Z: ≤ 2−b < 0.
 – x_t ∉ Z, |J| ≥ 2: ≤ b+2−t. x_t ∈ Z, t < m: ≤ 4−t ≤ 2.
 – x_j, t < j < m: ∉ Z: ≤ 3−j+(j−t−1) = 2−t ≤ 0; ∈ Z: ≤ 4−j ≤ 1, and = 1 only for j = 3.
 – x_m, m > t: ∉ Z: ≤ 3−t ≤ 1, and = 1 only if J = {2,m}; ∈ Z: ≤ 3−b ≤ 0.
 *J = ∅:* the sum is negative.
 *|J| ≥ 2, x_t ∈ Z:* r+2 ≤ 2+1.
 *|J| ≥ 2, x_t ∉ Z:* by F2 there is z_0 ∈ Z normal (≤ 2−b), or z_0 ∈ {x_{m−1},x_m} (≤ 3−b). Normal: r+2 ≤ (b+2−t)+(2−b)+1 ≤ 3. Not normal: r+2 ≤ (b+2−t)+(3−b)+1 ≤ 4, with 4 only if x_3 ∈ Z; then x_t, x_3, z_0 ∈ V, so r ≥ 3.
 *J = {t}, x_t ∈ Z:* r+2 ≤ 2.
 *J = {t}, x_t ∉ Z:* Z consists of q ≥ 2 normal vertices (F1), r ≥ q+1. t = m: ex(x_m) ≤ 3, r+2 ≤ 3+2(2−b) ≤ 1. t < m: with s = |S_{x_t}|, q+3 ≤ r+2 ≤ 3−t+s+q(2−b), so s ≥ q(b−1)+t; s ≤ N(x_t) ≤ 2b+2−t. So q(b−1) ≤ 2(b+1−t) ≤ 2(b−1): q = 2, t = 2, S := S_{x_2} = N_B(x_2), |S| = 2b. A high y ∈ S would be adjacent to all of S−y (exchange x_2 and y, y is missing: 2.1), so e(y) ≥ 2b−1; but e(x_k) ≤ 2b−2 for k ≥ 3. So x_2 has no high neighbour in B. As |S| = 2b > b there are y_1 ≁ y_2 in S. x_2 has 2b−1 neighbours in B−y_1, so some class contains at most one, and that one is normal: x_2 can be inserted. y_2 misses V−x_2+y_1: a ≥ 2. Contradiction. ∎
The arithmetic of the case |J| ≥ 2 was checked by enumeration for 5 ≤ m ≤ 12 (`smallchk.py`).

## U2. a = m−2 (b = 1), all m ≥ 5
Let β be the number of high vertices in X_0, Y the set of normal vertices of X_0, M_i the normal vertices of V_i that are not partners of vertices of Y, s(V_i) = Σ s_x over the high x ∈ V_i, h_i their number. Counting V_i: **|M_i| = s(V_i)+β−1−h_i.** An outlet of V_i is in M_i or is a high x with s_x = 0.
**U2.1 Theorem.** *β ≥ 3 in every state with a = m−2, for all m ≥ 5 and r ≥ 2.*
 β = 0: N(x) = s_x. h_i = 0 is impossible (|M_i| = −1). If h_i = 1: s_x = 0 gives |M_i| < 0; so x is no outlet, |M_i| ≥ 1, s_x ≥ 3. x_{m−1}, x_m have N ≤ 2 if s_x > 0 (they hit m−3 other classes), and s_x = 2 needs N ≥ 3 (1.4), so s_x ≤ 1. A class whose only high vertices are among x_{m−1}, x_m has s(V_i) ≤ 2 and needs s(V_i) ≥ 1+h_i: impossible for h_i = 1, 2. So each of the m−2 classes contains one of x_2,…,x_{m−2}: only m−3 vertices.
 β = 1: |M_i| = s(V_i)−h_i. h_i = 0 leaves no outlet. So h_i = 1 for all i; s_x = 0 gives −1; so |M_i| ≥ 1 and s_x ≥ 2. x_{m−1}, x_m have s_x ≤ 1, so both are in X_0: β ≥ 2.
 β = 2: m−3 high vertices are left for m−2 classes, so some h_i = 0 and M_i = {w}, w the outlet. A high x ∈ X_0 has neighbours in V_i only in M_i, so it is solo at w: against (0.2). ∎ (β = 2 uses no degree bound of a high vertex.)
**U2.2.** *β = 3, h_i = 0. Then M_i = {w,e}, w the outlet, all three high vertices of X_0 are adjacent to e, and for every y ∈ Y the normal partners of y form a clique.* The first part is (0.2). Let z_i ∈ V_i be the partner of y (normal), z_l ∈ V_l another normal partner. If z_l ≁ z_i, the neighbour of z_l in V_i is by 1.2 normal, no outlet, without neighbour in X_0: not in P_i, not w, not e. So z_l ~ z_i. If z_l ≁ z_k are both normal partners: the three high vertices → V_i; e, z_l, z_k → X_0; z_i → V_l; y → V_k; w starts the shift. Sizes: V_i: r−3+3, X_0: r+1−3−1+3 = r. z_l and z_k have their only neighbour in V_i at z_i, which has left; z_i's only neighbour in V_l is z_l; outlets are not adjacent to y or z_i (1.1, 1.2). Finish. ∎
**U2.3.** *β = 3: every y ∈ Y has a high partner, and r ≤ 2+(3a²−a−10)/(2a) < 3m/2−1.* β = 3 leaves m−4 high vertices for m−2 classes, so U2.2 applies. If all partners were normal they form a clique, and {y}∪partners has ≥ m−1 free colours each: Lemma K. Exchanging y with a normal partner z (1.2) changes neither β nor h_i; so z has a high neighbour too. So the disjoint sets {y}∪(normal partners of y) send ≥ p+(a−p) = a edges each to the a−2 high vertices outside X_0, whose degrees sum to ≤ Σ_{k=2}^{a−1}(2a+3−k) = (3a²−a−10)/2. And |Y| = r−2. ∎
**U2.4 Where this stops.** The smallest m not closed by this argument is m = 5, with β = 3: x_3 (say) outside X_0 joined to complete sets {y}∪partners. No argument without the exact degrees of the high vertices can exclude β = 3: with raised or unlimited degrees there are counterexamples with β = 3 (91 found for m = 5, 46 for m = 6), but none with β = 2 (227 searches). For m = 5, 14 of 83 patterns are left, for m = 6, 258 of 2,061; all are UNSAT (v8).

## U3. Any a, b: the exchange rules with parameters
Let a+b = m−1, V_i a *terminal* class (every other accessible class reaches Z avoiding V_i).
(P1) y ∈ B normal: e(y) ≤ b−1−(number of extra neighbours in accessible classes). High: e(x_i) ≤ a+2b−i−extra, e(x_m) ≤ b−extra.
(P2) *Goodness.* B−y is equitably b-colourable if for every high x_i ∈ B−y: #{k < i : x_k ∉ B−y}+extra(x_i) ≥ a. In particular all y ∈ B are good if x_2,…,x_{a+1} are accessible. [BKT(r,b): position i−1−# must allow e(x_i).]
(P3) y good, solo at z ∈ V_i: z is no outlet and hits all other a−1 accessible classes; normal z: N(z) ≤ b.
(P4) *Insertion.* z ∈ V_i, y ∈ S_z good: z can be inserted into B−y if z is normal, or if every high x_j in B−y+z, j < m, has at least a−1 smaller indices missing there, and at least a high vertices are missing if x_m is present. [2.1 with d′(x_j) ≤ a+2b−j.]
(P5) *Gain.* If (P4) applies to y_1 ∈ S_z, then y_1 is adjacent to all of S_z.
(P6) *Exact exchange.* y_1 ≁ y_2 in S_z, z not the only outlet: B−y_1−y_2+z is not equitably b-colourable.
For a = 1 these give U1, for b = 2 (m = 5) they are (R1)–(R5).
**U3.1 Theorem (m ≥ 5, 1 ≤ a ≤ b).** *If all y ∈ B are good, in particular if x_2,…,x_{a+1} are accessible, then every terminal class contains a high vertex.*
Proof. Let y ∈ B give weight 1/n_i(y) to each of its n_i(y) ≥ 1 neighbours in V_i; the total is br+1. Let z ∈ V_i be normal. If S_z ≠ ∅, z gets ≤ N(z) ≤ b (P3). If S_z = ∅, z gets ≤ N(z)/2 ≤ (a+b)/2 ≤ b. So the total is ≤ br. ∎
*With high vertices in V_i:* 1 ≤ Σ (w(x)−b) over the high x ∈ V_i, where w(x_k) ≤ b+(m−k)/2 if S is a non-empty clique and w(x_k) ≤ (2a+2b+1−k)/2 if it is empty.
**U3.2 What is missing for 2 ≤ a ≤ m−3.** (1) Goodness. For a = 1 it came from choosing the state with t least. For a ≥ 2 the same choice (first a indices of accessible high vertices lexicographically least) does not prove that the first bad x_j is itself good. (2) For a ≥ 2, S_z∪{z} can be a K_{b+1} without a contradiction, since it is not transversal; (R6) is the case b = 2.
