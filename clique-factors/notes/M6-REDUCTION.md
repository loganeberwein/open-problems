# m = 6: reduction, and the cases a = 4 (closed) and a = 1; uniform statements for all m ≥ 5

Status: written proofs. The referee confirmed 1.1–1.5 for m = 6 and their extension to every m (1.1, 1.2, 1.4: m ≥ 4; 1.5: m ≥ 5), with the additions marked below. The rest is not refereed. Not in Lean, except what the repository README names. a = 2 and a = 3 for m = 6 are open, so BKT(r,6) with four or more deficient vertices is **not** proved here.

## 0. Rooted_m and the reduction
Let m ≥ 5. High vertices x_2,…,x_m with d⁺(x_i) ≤ D_i := max(m, 2m−1−i), all others (normal) d⁺ ≤ m−1; d⁺(v) = d_H(v)+[v ∉ Z]. m = 6: D = 9, 8, 7, 6, 6; normal 5. So outside Z: d_H ≤ 8,7,6,5,5 and 4.

**Rooted_m(r,m).** H has (m−1)r+1 vertices, ∅ ≠ Z ⊆ V(H), the bounds above, and a proper colouring with classes X_0 of size r+1 and m−2 classes of size r (a state). Then H−z has an equitable (m−1)-colouring for some z ∈ Z (finish).

**Reduction (Theorem R′, `T4-REQUIREMENTS.md` §1, with t = m).** BKT(r,m−1) and Rooted_m(r,m) imply BKT(r,m), for any number of deficient vertices. With BKT(r,5) (`M5-ALL-R-PROOF.md`): **BKT(r,6) follows from Rooted_6(r,6).** Rooted_m(1,m) is trivial.

Counterexample and state are chosen as for m = 5: r least, |Z| least, most edges; then a largest, then the high vertices in accessible classes heaviest (x_2 > … > x_m). a = number of accessible classes of size r, b = m−1−a, 1 ≤ a ≤ m−2. A vertex v of an accessible class C is an *outlet* if v ∈ Z, or if v has no neighbour in some class that reaches Z by a path avoiding C. Facts (0.1), (0.2) and Lemma K hold as for m = 5, with m−1 colours: a vertex of a transversal K, K∩Z = ∅, with l edges leaving K has ≥ m−1−l free colours; if the sorted numbers are ≥ 1,2,…,m−1 we finish; ≤ m−1 leaving edges are impossible (if exactly m−1: provided no vertex has all of them and some vertex has none).

For m = 6 the four cases are a = 1,2,3,4.

## 1. a = m−2 (every class except X_0 accessible)
B = X_0 is independent; every y ∈ X_0 is good; a normal y ∈ X_0 has d_H(y) ≤ m−2, so exactly one neighbour (partner) in each of V_1,…,V_{m−2}, and is solo everywhere.

**1.1.** *A partner z ∈ V_i of a normal y ∈ X_0 is not in Z, is not an outlet vertex, and hits every other V_j. If z is normal: N_B(z) = {y} and z has exactly one neighbour in each V_j, j ≠ i.*
z ∈ Z or z outlet: (0.2). If z misses V_j: y → V_i, z → V_j, shift along a shortest path from V_j to Z; a vertex w entering V_i on this path is an outlet vertex, so y is not solo at w, so w ≁ y. (Referee.) The shifting path from V_j may pass through V_i. Take it simple. A vertex moving into V_i is an outlet of its class, so it is not adjacent to y. The vertex leaving V_i is an outlet, so it is not z. Last sentence: d_H(z) ≤ m−2 = 1+(m−3).

**1.2 (exchange).** *Let y ∈ X_0 be normal, z ∈ V_i a normal partner of y, u ∈ V_j the neighbour of z, u normal and not a partner of y. Then u ∉ Z, N_B(u) = ∅, u has exactly two neighbours in V_i and exactly one in every V_k, k ≠ i,j; and that one is not a normal partner of a normal vertex of X_0.* (u is *of type (j,i)*.)
Exchange y and z. V_i−z+y and X_0−y+z are independent (1.1); outlet vertices are not adjacent to y and z is none, so all classes stay accessible. (Referee.) Fix a tree of outlet moves leading every class to Z. Each move into V_i is made by an outlet, which is not adjacent to y. The move out of V_i, or the Z-vertex in V_i, is not z. So the tree survives the exchange. z is a normal vertex of the new X_0 with partner u. By 1.1 the only neighbour of u in X_0−y+z is z, so N_B(u) ⊆ {y}, so N_B(u) = ∅; u has exactly one neighbour in V_i−z+y, so two in V_i; and exactly one in V_k. If that one were a normal partner of a normal y', the same argument with (y',k) gives two neighbours in V_k. ∎

**1.3.** *Let y be normal, all its partners z_1,…,z_{m−2} normal, Γ the graph they induce in H. Then for some k with 3 ≤ k ≤ m−2 at least k of the z_i have degree ≤ k−3 in Γ. For m = 5: Γ has no edge. For m = 6: Γ has maximum degree ≤ 1.*
Lemma K for {y,z_1,…,z_{m−2}}: y has m−1 free colours, z_i has ≥ (m−1)−(m−3−deg_Γ z_i) = 2+deg_Γ z_i. If the k-th smallest of these is ≥ k for all k ≤ m−2, finish. If partners of y with high ones among them are considered, a high partner x_i has ≥ m−1−(D_i−2) free colours; this gives the analogous restriction used in the program.
*Corollary (final form, referee).* Let n = m−2. The partners send n(m−3) − Σdeg_Γ edges to non-partners. If k partners have degree ≤ k−3, then Σdeg_Γ ≤ k(k−3) + (n−k)(n−1), convex in k and at most n(n−3) at k = 3 and k = n, so at least 2n edges leave. (Γ of maximum degree ≤ 1 is special to m = 6; for general m only the k-form is used.)
*General Lemma K for high partners (referee).* If x is a high partner of y, it has at least max(0, m+1−D_x+(number of partners of y adjacent to x)) free colours; finish if the sorted free colours of y and its partners are ≥ 1, 2, …, m−1. [x ∉ Z by 1.1, so d_H(x) ≤ D_x−1; one edge goes to y.]

**1.4.** *A high x ∈ V_i solo for exactly two normal vertices of X_0 has N(x) ≥ 3.* (Exchange.)

**1.5 Theorem (all m ≥ 5).** *If a = m−2 then*
 r ≤ ((m²−m+2)/2)·(2m−3)/(2m−4) + (3m−5)/4 − 2.
(m = 5: 13, m = 6: 19; improved below.)
Proof. Y = normal vertices of X_0, h_B = |X_0∖Y|, A = high vertices outside X_0, s_x = number of y ∈ Y solo at x, S = Σ_A s_x, q = number of y ∈ Y with all partners normal, U = vertices of some type (j,i). r+1 = |Y|+h_B, |Y| ≤ q+S. In V_i there are |Y|−Σ_{x∈V_i}s_x normal partners, so |U| ≤ Σ_i(r−|Y|+Σ s_x−#high) = (m−2)(h_B−1)+S−|A|. By 1.2 and 1.3 the q vertices give ≥ (2m−4)q pairs (normal partner, neighbour) whose neighbour is in U or high; a vertex of U is in ≤ 2 of them, a high x in ≤ D_x−s_x. So (2m−4)q ≤ 2(m−2)(h_B−1)+2S−2|A|+Σ_A D_x−S, and
 r ≤ 2h_B−2+Σ_{x∈A}[s_x(2m−3)+D_x−2]/(2m−4).
If s_x > 0 then x ∉ Z hits m−3 other classes: s_x ≤ D_x−m+2. With that every x ∈ A contributes more than 2, so the bound is largest for h_B = 0; sum up. ∎
*Improvement (referee).* The bound improves by 1 + (m−1)/(2m−4): every V_i has an outlet, and a high x with s_x > 0 lies outside Z. (m = 5: 11, m = 6: 17.)

**1.6 Exact values.** The integer program with all of 1.1–1.4 (`cntm.py`; m = 5: the same optimum 7 as the separate program `b1cnt.py`): **m = 5: r ≤ 7; m = 6: r ≤ 9**, and r = 9 only for x_2,x_3,x_4 in one class V_i and x_5,x_6 ∈ X_0.

**1.7 Pattern.** By 1.1 the numbers of y ∈ Y for each partner type (in every V_i: normal, or which high vertex) determine all edges between Y and V_1∪…∪V_{m−2} up to names. The program lists all feasible patterns: m = 6: 111, 236, 400, 503, 440, 271, 97, 3 for r = 2,…,9 (2,061 in total).

**1.8 Theorem.** *For m = 6 no counterexample has a = 4.* Each of the 2,061 patterns is UNSAT (`runb1.py 6`): 3,996 certificates (some patterns are split by the order in which classes become accessible), 109 million hints, all accepted by lrat-check and cake_lpr.

## 2. a = 1, for all m ≥ 5
b = m−2, V the accessible class, n(y) ≥ 1 the number of neighbours of y ∈ B in V. d'(w) denotes the degree in the graph that is being coloured.

**2.1 Insertion Lemma.** *Let G be a graph, u ∈ V(G), C_1,…,C_b a proper colouring of G−u. Let I ⊊ {2,…,m} and let {x_j : j ∈ I} ⊆ V(G) be such that d'(x_j) ≤ 2b+1−j for j < m, d'(x_m) ≤ b, and d'(w) ≤ b−1 for all other vertices. Then G has a proper b-colouring with class sizes |C_1|,…,|C_b| except that one class is larger by one, reached from C by: u enters a class or replaces its only neighbour there, the replaced vertex continues in the same way.*
Proof. The current unplaced vertex w enters a class without neighbours of w if there is one; this is so if d'(w) ≤ b−1. Otherwise w = x_j. If some class contains exactly one neighbour of w and it is not high, replace it; it then enters a free class. Otherwise let h be the number of classes with exactly one neighbour, all of them high: d'(w) ≥ h+2(b−h), so h ≥ 2b−d'(w), i.e. h ≥ j−1 for j < m and h ≥ b = m−2 for j = m. For j = m this contradicts |I∖{m}| ≤ m−3 (or m ∉ I). For j < m only j−2 indices are smaller than j, so one of these neighbours is x_{j'} with j' > j; replace the one with the largest index. The index of the unplaced high vertex increases, so the process stops. ∎

**2.2.** *Let y ∈ B be good and high, z ∈ V normal or lighter than y. Then y is not solo at z.*
Otherwise z ∉ Z, V' = V−z+y meets Z. Apply 2.1 to G = H[B−y+z], u = z, C an equitable colouring of B−y; x_y is missing. If a vertex of B that is replaced misses V' we finish (it enters V', a vertex of Z leaves). So replaced vertices have a neighbour in V', and d' ≤ d_H−1: ≤ 2m−3−j = 2b+1−j for x_j (j < m), ≤ m−2 = b for x_m, ≤ m−3 = b−1 for normal vertices; and d'(z) = N(z)−1 satisfies the same bounds. (2.1 uses the bounds only for z and replaced vertices.) The new state is heavier. ∎

**2.3.** *Every y ∈ B is good. A high x_j ∈ B has n(x_j) ≥ 2 unless it is solo at a heavier high vertex.*
e(x_j) ≤ 2b+2−j−n(x_j) for j < m, e(x_m) ≤ b+1−n(x_m), normal e ≤ b−1. BKT(·,b) needs: i-th largest degree ≤ max(b,2b−1−i) for i ≤ b, others ≤ b−1. Induction on i: remove x_i. A high x_l, l > i, has position ≤ l−2 and e ≤ 2b+1−l. A high x_j, j < i, is either solo at a heavier vertex of V, then its position is ≤ j−2 and e ≤ 2b+1−j; or n ≥ 2, its position is ≤ j−1 and e ≤ 2b−j. At most m−2 = b high vertices are left. So x_i is good, and by (0.2) and 2.2 the statement on n(x_i) follows. The same count for normal y; if all of x_2,…,x_m ∈ B then n ≥ 2 for all, and e(x_m) ≤ b−1. ∎

**2.4.** *z ∈ V∩Z: S_z = ∅. z ∈ V∖Z normal: S_z is a clique of normal vertices, |S_z| ≤ m−3.* As for m = 5: if y_1 ≁ y_2, then V−z+y_1, z has ≤ b−1 neighbours in B−y_1, y_2 misses the new class, so a ≥ 2. |S_z| = m−2 gives a component K_{m−1}: Lemma K.

**2.5.** *X_B = set of high vertices in B, |X_B| ≤ m−3, z ∈ V∖Z high. Then S_z is a clique, |S_z| ≤ b. If |S_z| = b then S_z contains a high vertex.* If y_1 ≁ y_2: 2.1 for B−y_1+z (some x_j is missing, as |X_B|+1 ≤ m−2). A replaced vertex that misses V−z+y_1 finishes; otherwise y_2 stays and its class is accessible: a ≥ 2. H[B] is b-coloured, so |S_z| ≤ b. If |S_z| = b, K = {z}∪S_z is a K_{m−1} disjoint from Z; if z = x_i is its only high vertex, it has ≤ m−i ≤ m−2 (x_m: 1) leaving edges: Lemma K.

**2.6 Theorem (m ≥ 5; uses BKT(·,m−2)), as repaired by the referee.** *If a = 1 then r ≤ (m²−5m+8)/2.* (m = 5: 4; m = 6: 7. For m = 4 a normal z ∈ Z has only ex ≤ 0.)
Proof. val(z) = N(z)+|S_z|; 2(br+1) ≤ Σ_{z∈V}val(z), so r+2 ≤ Σ_{z∈V}ex(z), ex(z) = val(z)−(2b−1). Normal z ∉ Z: ex ≤ 0. Normal z ∈ Z: ex ≤ (m−1)−(2m−5) = −(m−4).
 If none of x_2,…,x_m lies in V, the sum is negative. If exactly one, x_i, lies in V, use |S_z| ≤ N(z): ex(x_i) ≤ 2m−3, and the cost of Z gives r+2 ≤ 2m−4 ≤ (m−1)(m−2)/2, and with the cost m−4: r+2 ≤ m+1.
 Otherwise |X_B| ≤ m−3, and 2.5 applies: x_i ∉ Z has ex ≤ m−i (i < m), ≤ 1 (i = m), plus 1 if |S_z| = b; the S_z are disjoint, so the extra 1 occurs at most |X_B| times, and each element of X_B is missing in the sum, where it would count ≥ 1. With the cost of Z: r+2 ≤ (m−1)(m−2)/2+1−(m−4). ∎
 (If V∩Z contains no normal vertex, see F1, F2 in `UNIFORM-M.md`.) Superseded by Theorem U1 there: a = 1 is impossible for all m ≥ 5.

## 3. What is left for m = 6
| a | b | status |
|---|---|---|
| 4 | 1 | impossible (1.8) |
| 3 | 2 | open; B = two classes, normal e ≤ 1, H[B] as in (R1); the rules (R1)–(R8) have to be stated for three accessible classes |
| 2 | 3 | r ≤ 102 if every high vertex of B has a smaller accessible one (`UNIFORM-M.md`, U4, U5); otherwise open |
| 1 | 4 | impossible (`UNIFORM-M.md`, U1) |

2.1 was tested on 400,000 random insertions (`inslemma.py`). The count and the encoding of §1 were tested with states of genuine counterexamples for raised degree bounds (`ctlpat.py`): 37 with m = 5 and 39 with m = 6, all accepted.
