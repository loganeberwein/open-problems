> **Unrefereed written proof. Not formalised in Lean.** See [README.md](README.md).

# Three deficient vertices: every r and every m

**Theorem.** Let r ≥ 2, m ≥ 1, and let G be a graph on rm vertices that satisfies BKT(r,m) and has at most three deficient vertices (d_4 ≥ (r−1)m). Then G has a K_r-factor.

For r = 3 this is a case of Li and Zhang, arXiv:2612.07708. m ≤ 3 is `bkt_m_le_three` (Lean), m = 4 is `M4-ALL-R-PROOF.md`, m = 5 is `T3-M5-PROOF.md`. **This file proves m ≥ 6.** There is no computation in it and no search over m. Status: written proof, not in Lean, not refereed.

## 0. Conventions

By `T3-NOTES.md` (Reduction) it is enough to prove Rooted₃(r,m). In the form used here:

> H has (m−1)r+1 vertices, Z ⊆ V(H), Z ≠ ∅. Add a formal class ρ (the *root*); v *hits* ρ iff v ∉ Z. Put d⁺(v) = d_H(v) + [v ∉ Z]. Then d⁺(x_2) ≤ 2m−3, d⁺(x_3) ≤ 2m−4, and d⁺(v) ≤ m−1 for every other vertex (*normal*). H has a *state*: a proper colouring with m−1 classes, one (X_0) of size r+1, the others of size r. Conclusion: H−z has a proper colouring with m−1 classes of size r for some z ∈ Z.

Take a counterexample with r least. r ≥ 3, since r = 1 is trivial and r = 2 follows from BKT(2,m). *Finish* = reach the conclusion.

v *hits* a class if it has a neighbour in it, otherwise it *misses* it. Arc i → X (X ≠ i): some vertex of i misses X. A = the classes with a path to ρ, including ρ; α = |A| ≥ 2; b = m−α ≥ 1; B = the vertices in no class of A. X_0 ∉ A, otherwise shift one vertex along each arc of a path: finish. So |B| = br+1, B ∩ Z = ∅, and every y ∈ B hits every class of A.

For y ∈ B, e(y) = degree in B. For z in a class i ∈ A, N(z) = number of neighbours in B, S_z = {y ∈ B : z is the only neighbour of y in i}; z is *solo* for y ∈ S_z. y is *good* if B−y has an equitable colouring with b classes of size r. *High* = x_2 or x_3. A class is normal if it has no high vertex. (ρ counts as neither.)

**Facts used, all in Lean:** HS (`hs_all`: maximum degree ≤ b−1); C1 (`oneHigh`: one vertex of degree ≤ 2b−2); C2 (`twoHigh`: degrees ≤ 2b−2 and ≤ 2b−3); C3 (`exceptional`: if one vertex x has degree 2b−1, the rest ≤ b−1, and there is no equitable b-colouring, then every non-neighbour of x has degree b−1 and no common neighbour with x). Each holds for class size k and, after adding a K_{b−1} disjoint from the graph, for bk+1 vertices with class sizes k+1, k, …, k.

**Elementary bounds.**
(0.1) y ∈ B normal: e(y) ≤ b−1, and y is non-solo in at most b−1−e(y) classes of A.
(0.2) z normal in i ∈ A, missing μ classes of A∖{i}: N(z) ≤ b+μ.

**b ≥ 2.** Proposition 1 of `T3-M5-PROOF.md` (every m ≥ 5) says b = 1 is impossible.

## 1. Exchanges

**1.1.** Let z ∈ i be solo for a good y, and let X ∈ A∖{i} reach ρ by a path avoiding i. Then z hits X.
*Proof.* Otherwise y → i, z → X, shift along the path, colour B−y: finish. ∎
The vertex u of i that starts a shortest path from i to ρ is the *outlet vertex*. By 1.1, u is solo for no good y; so u ≠ z.

**Warning about degrees.** If z ∈ i is moved into B, each neighbour of z in B gains one degree. By (0.1) a normal y ∈ B with at least two neighbours in i has e(y) ≤ b−2, so it stays normal. A y ∈ S_z stays normal unless e(y) = b−1; call such a y *full*. A full y is solo in every class of A.

**1.2 (exact exchange).** Let y_1 ≁ y_2 be in S_z, z ∈ i. If B−y_1−y_2+z has an equitable b-colouring, we finish: put i−z−u+y_1+y_2, u starts the shift. If B is normal, N(z) ≤ b+1 and every full vertex of S_z∖{y_1,y_2} is adjacent to y_1 or y_2, then B−y_1−y_2+z is normal, and HS applies.

**1.3 (gain).** Let i be normal, z ∈ i, N(z) ≤ b, y_1 ≁ y_2 in S_z, y_1 good. Take an equitable colouring of B−y_1. z has at most b−1 neighbours there, so it has a free class. Put y_1 into i' = i−z+y_1 and z into the free class. This is a state; y_2 misses i', so the class of y_2 has an arc to i'. A class of A stays accessible if it reaches ρ avoiding i, or if it has a witness into i that is not adjacent to y_1. So if all of A stays accessible, α increases (or the big class is accessible and we finish).

**1.4 (throwing out a high vertex).** Let B be normal, x ∈ V high, V ∈ A, N(x) ≤ 2b, y_1 ≁ y_2 in S_x. Then we finish, or there is a state in which V' = V−x+y_1 replaces V, the other classes of A are unchanged, and the class of y_2 has an arc to V'.
*Proof.* In an equitable colouring of B−y_1, x has at most 2b−1 neighbours, so some class has at most one. None: x joins it. One, c: x replaces c. If c misses V' (for instance c = y_2), then c → V' and the outlet vertex starts the shift: finish. Otherwise c has a neighbour in V', in each class of A∖{V}, and x, so at most (α+b−1)−(α+1) = b−2 neighbours in the b−1 other classes, and it has a free class. ∎

**1.5 (two counts).** Let i ∈ A be normal.
 *Half count:* 2br+2 ≤ Σ_{z∈i} (N(z)+|S_z|). The summand is the *value* of z.
 *Clique count:* let D be a set of t ≥ b normal classes, G a set of pairs (z,y), z ∈ ∪D solo for y, such that each G_z = {y : (z,y) ∈ G} is a clique of normal vertices and each y in a set Y ⊆ B of normal vertices is in at least t−b+1+e(y) pairs. Then t|Y| ≤ b·#{z : G_z ≠ ∅}.
*Proof of the second.* Weight b/|G_z| on (z,y). With C = e(y)+1 ≤ b, |G_z| ≤ C, so y receives at least (t−b+C)b/C ≥ t, because (t−b)(b−C) ≥ 0. ∎

**1.6 (minimal cuts).** Let ρ ∈ P ⊆ A be *connected* (every class of P reaches ρ inside P), P ≠ {ρ}. For U ∈ P let T_P(U) be the classes of P∖{U} that do not reach ρ inside P∖{U}. T_P(ρ) ≠ ∅. Let D = T_P(U) be inclusion-minimal among the non-empty ones. Then each class of P∖D reaches ρ inside P∖D; P∖{i} is connected for i ∈ D; and vertices of ∪D hit every class of P∖(D∪{U}) (paper, Theorem A, step 2). If T_P(U') ≠ ∅, there is such a D inside T_P(U').

## 2. Both high vertices in accessible classes, and a normal accessible class

**Proposition U.** No state has x_2, x_3 in classes of A while some class of A∖{ρ} is normal.

The degrees of x_2, x_3 are not used.

*Proof.* Suppose there are such states; take one with **α maximum among them**. B is normal, all y ∈ B are good. 𝓗 = the classes with a high vertex, 1 ≤ |𝓗| ≤ 2. A gain (1.3) in a normal class that keeps all of A accessible gives such a state with larger α: contradiction.

### 2.1 The clean case
Let D be a set of t ≥ 1 normal classes and M ⊆ A∖D with
 (1) for i ∈ D every class of A∖{i} reaches ρ avoiding i;
 (2) vertices of ∪D hit all of A∖(D∪M);
 (3) |M| ≤ 3, and if |M| = 3 then M = {U}∪𝓗, |𝓗| = 2, and U reaches ρ avoiding D∪𝓗.
**Then we finish.**

Let z ∈ i ∈ D. If S_z ≠ ∅, z hits all of A∖{i} (1.1), so N(z) ≤ b, S_z is a clique (1.3; by (1) all of A stays accessible), value ≤ 2b. If S_z = ∅, N(z) ≤ b+t−1+|M|.

*b ≤ t.* Clique count with all solo pairs, Y = B: t(br+1) ≤ btr. Contradiction.
*b ≥ t+1 and b+t−1+|M| ≤ 2b.* All values are ≤ 2b: contradiction with the half count.
*The gap: b = t+1, |M| = 3.* Fix i ∈ D. T = (D∖{i})∪𝓗, |T| = t+1 = b. Write N(z) = b−δ_z for solo z (δ ≥ 0), N(z) = 2b−γ_z for non-solo z (γ ≥ −1); ν = number with γ = −1 (*extreme*); exc(y) = (neighbours of y in i) + [y solo in i] − 2 ≥ 0. Summing values:
 (2.a) ν−2 = Σ_y exc(y) + Σ_{solo} (b+δ_z−|S_z|) + Σ_{γ_z≥0} γ_z.
All terms are ≥ 0, and b+δ_z−|S_z| ≥ 2δ_z. Edges to classes of A outside D∪M are at least one each, so by d⁺ ≤ m−1:
 (2.b) a non-solo z sends at most 1+γ_z edges to T∪{U}; a solo z sends at most b+δ_z edges to T.
*(i) Some y has exactly two neighbours z_1, z_2 in i, with γ(z_2) = −1 and γ(z_1) ∈ {−1,0}.* Otherwise each of the (2b+1)ν edges from extreme vertices to B ends in a y with exc(y) ≥ 1 (at most exc(y)+2 ≤ 3exc(y) such edges per y), or in a y whose other neighbour is a solo z (at most b−δ_z−|S_z| per z), or one with γ ≥ 1 (at most 2b−γ ≤ (2b−1)γ). By (2.a), (2b+1)ν ≤ (2b−1)(ν−2). Contradiction.
*(ii) Let X ∈ T, v ∈ X, v ≁ y. Then v has a neighbour in i∖{z_1,z_2}.* Suppose not. z_2 misses all of T∪{U}. z_1 has at most one edge to T∪{U}, so it misses U or misses X. So one of z_1, z_2 can go to U and the other to X. Put i−z_1−z_2+v+y and X−v+(one of them); the other goes to U and starts the shift to ρ, which avoids D∪𝓗; colour B−y: finish.
*(iii)* y has at most 2b−2 neighbours in ∪T (it has 2 in i and at least one in each class outside T∪{i}). By (ii) at least br−2b+2 edges go from i∖{z_1,z_2} to ∪T. By (2.b) and (2.a), with σ = number of solo z ≤ r−ν ≤ r−2, their number is at most bσ + Σδ + Σ_{γ≥0}γ + (r−σ−ν) ≤ bσ+(ν−2)+(r−σ−ν) = (b−1)σ+r−2 ≤ b(r−2). Contradiction. ∎(2.1)

### 2.2 Minimal cuts of A lie in 𝓗
(★) *Every minimal cut D_0 = T_A(U) satisfies D_0 ⊆ 𝓗.* Otherwise 2.1 applies to D = D_0∖𝓗, M = {U}∪(D_0∩𝓗). If |M| = 3 then 𝓗 ⊆ D_0 and U reaches ρ avoiding D_0.

(★) holds in every state with both high vertices accessible, a normal accessible class, and α maximum.

### 2.3 Reduction to blocked classes
We look for a connected P ⊆ A with 𝓠 = A∖P ⊆ 𝓗, P ≠ {ρ}, and a minimal cut D = T_P(U) of P consisting of normal classes; M = {U}∪𝓠. Then (2) and (3) of 2.1 hold. Call i ∈ D *blocked* if some class of 𝓠 does not reach ρ avoiding i. If no class of D is blocked, 2.1 finishes. Write O(W) for the set of X with W → X.

*|𝓗| = 1, 𝓗 = {W}.* By (★) W is a minimal cut, so P = A∖{W} is connected, and P contains a normal class. i is blocked iff O(W) = {i}.

*𝓗 = {W_2,W_3}.* By (★) one of them, say W_2, has P_1 = A∖{W_2} connected.
 (a) *P_1∖{W_3} not connected.* Take D ⊆ T_{P_1}(W_3); W_3 ∉ D, so D is normal; 𝓠 = {W_2}. i is blocked iff O(W_2) = {i}.
 (b) *P = P_1∖{W_3} connected; W_3 is not a cut class of A (T_A(W_3) = ∅).* 𝓠 = 𝓗. Each of W_2, W_3 reaches ρ avoiding the other, so has an arc into P. If W_2 is the reason that i is blocked, then O(W_2)∩P = {i}; if also W_2 → W_3, then W_3 too has only i in P.
 (c) *P as in (b), T_A(W_3) ≠ ∅.* By (★) a minimal cut inside T_A(W_3) is {W_2}, so O(W_2) = {W_3} (a class of P reaches ρ avoiding W_3). i is blocked iff O(W_3)∩P = {i}; then both W_2 and W_3 depend on i: a *chain*.
So at most two classes are blocked, and if two are, u_2 and u_3, then we are in (b) with O(W_2) = {u_2}, O(W_3) = {u_3}.

If u is blocked, call W ∈ 𝓠 *direct at u* if O(W)∩P = {u}, and fix v_W ∈ W missing u (v_2, v_3 for W_2, W_3). In a chain only W_3 is direct, and v_2 ∈ W_2 misses W_3.

**2.4.** Let u be blocked, z ∈ u solo for y.
 (a) z hits every class of P∖{u}, and every class of 𝓠 that reaches ρ avoiding u. (1.1)
 (b) If W is direct at u and z misses W, then y ~ v_W. In a chain, if z misses W_2 or W_3, then y ~ v_3.
 *Proof.* y → u, z → W, v_W → u, the outlet vertex of u starts the shift inside P∖{u}: finish. In a chain, if z misses W_2: z → W_2, v_2 → W_3, v_3 → u.
 (c) If W is direct at u and y' ∈ B, y' ~ v_W, then y' is non-solo in W, so e(y') ≤ b−2. *Proof.* Otherwise v_W is solo for y' and must hit u (1.1; u reaches ρ inside P).
Call the pair (z,y) *covered* if y ~ v_W for some W direct at u. If S_z has an uncovered pair, z hits all of A∖{u}, N(z) ≤ b, value ≤ 2b.

**2.5. Some class i ∈ D is not blocked.** The proof of 2.1 for b ≥ t+1 uses only one class i with property (1), so b ≤ t. Clique count: G = solo pairs without the covered ones. If y loses the class u, it is non-solo in a class W ∉ D, different for different u. By (0.1) y is in at least t−b+1+e(y) pairs. G_z is a clique by 1.3: N(z) ≤ b, and for uncovered y_1 the classes that are direct at u keep their witnesses v_W into u' (in a chain, W_2 → W_3 is unchanged). Contradiction as in 2.1.
The same count works if b ≤ t in general. So from here on all classes of D are blocked, t ≤ 2 and **b ≥ t+1**.

**2.6. t = 2.** D = {u_2,u_3}, case (b), b ≥ 3, W_2 hits everything except u_2, W_3 everything except u_3. Consider i = u_2. A solo z hits everything except possibly W_2. If it misses W_2, all of S_z is covered, so e ≤ b−2 on S_z (no full vertices) and N(z) ≤ b+1; S_z is a clique by 1.2, so |S_z| ≤ b−1. All solo values are ≤ 2b. Non-solo z: N(z) ≤ b+4. For b ≥ 4 the half count is violated. Let b = 3. This is the gap b = t+1 again, except that solo z with δ_z = −1, |S_z| ≤ b−1 may occur. Their term b+δ−|S| in (2.a) is still ≥ 0, (2.b) still holds, and Σδ+Σ_{γ≥0}γ ≤ ν−2 still holds, so (ii), (iii) are unchanged. Only (i) needs care. Suppose some z ∈ u_2 has δ_z = −1.
 – *No high vertex x of W_2 misses u_2.* Otherwise exchange x and z: W_2' = W_2−x+z, u_2' = u_2−z+x. B is unchanged; all classes of A stay accessible (z ∈ W_2' misses u_2', the outlet vertex of u_2 stays), so α is still maximum. W_2' and possible new accessible classes have arcs only to each other and to u_2', so T(u_2') contains W_2' and not W_3, and is normal. This contradicts (★).
 – So v_2 is normal, and it hits everything except u_2: N(v_2) ≤ b+1 = 4.
 – If a y with exactly two neighbours in u_2, an extreme z_2 and a z_1 with δ = −1, has y ≁ v_2: z_1 → W_2, v_2 → u_2, y → u_2, z_2 → U and shift: finish. So such y are neighbours of v_2 outside the sets S_{z}, and there are at most 3. The count in (i) becomes 7ν ≤ 5(ν−2)+3. Contradiction. So (i) holds, and we finish as in 2.1.

**2.7. t = 1, D = {u}, b ≥ 2, not a chain.** Let z ∈ u be solo and miss μ classes of 𝓠. These are direct at u, and every y ∈ S_z is adjacent to the corresponding v_W, so e(y) ≤ b−1−μ. N(z) ≤ b+μ. For μ = 0 the value is ≤ 2N(z) ≤ 2b. For μ ≥ 1, S_z is a clique by (2.c) below, so |S_z| ≤ b−μ and the value is ≤ 2b.
 (2.c) *Let u be blocked, D = {u}, z ∈ u solo, y_1 ≁ y_2 in S_z. Then contradiction, provided N(z) ≤ b+2 and b ≥ 2.* If y_1 or y_2 is uncovered, N(z) ≤ b and 1.3 applies. If both are covered, e(y_1), e(y_2) ≤ b−2. A full q ∈ S_z is uncovered (2.4c), so by the first case it is adjacent to all other vertices of S_z; so no full vertex gives trouble in 1.2. If N(z) ≤ b+1, HS applies; if N(z) = b+2, z has degree b ≤ 2b−2 in B−y_1−y_2+z and C1 applies.
 Non-solo: N(z) ≤ b+1+|𝓠|. If this is ≤ 2b, the half count is violated. Remaining: |𝓠| = 2, b = 2. Then μ ≤ 1, every y has at most two neighbours in u (0.1), and (2.a) reads ν−2 = Σ_{solo}(4−value)+Σ_{γ≥0}γ. Let z_2 be extreme (it misses U, W_2, W_3) and y ~ z_2, z_1. By (0.1) y is solo elsewhere, so y ≁ v_W for direct W (2.4c). If z_1 misses U or a direct W, then one of z_1, z_2 goes to U, the other to W, v_W → u, y → u: finish. So z_1 hits U and the direct classes. A solo such z_1 has N ≤ 2, takes at most one edge of this kind and then has value ≤ 3; a non-solo one has γ ≥ 1 (it has ≥ 2 edges to {U}∪𝓗) and takes at most 4−γ ≤ 3γ. So 5ν ≤ 3(ν−2). Contradiction.

**2.8. t = 1, D = {u}, b ≥ 2, chain W_2 → W_3 → u.** Solo z: value ≤ 2b if some pair is uncovered. If all are covered, N(z) ≤ b+2, S_z is a clique (2.c) with e ≤ b−2, |S_z| ≤ b−1, value ≤ 2b+1. Equality (*big* z) requires N(z) = b+2, so z misses W_2 and W_3. Non-solo: N(z) ≤ b+3.
 **Claim.** If a solo z ∈ u misses W_2 and W_3, then every vertex of W_3 that misses u is normal. *Proof.* If a high x ∈ W_3 misses u, exchange: W_3' = W_3−x+z, u' = u−z+x. All of A stays accessible, α is still maximum (W_2 → W_3' by v_2, W_3' → u' by z). High classes are now u' and W_2. W_3', W_2 and new accessible classes have arcs only to each other and to u', so they form T(u'). By (★) the minimal cut inside T(u') is {W_2}. Now we are in case (a) of 2.3 with u' in the role of W_3: |𝓠| = 1, which 2.1, 2.5 and 2.7 exclude. ∎
 So if big z exist, v_3 is normal and hits P∖{u}; N(v_3) ≤ b+2, and v_3 is adjacent to all of S_z for each big z.
 *b ≥ 3.* Non-solo values are ≤ b+3 ≤ 2b, so there are k ≥ 2 big z, and k(b−1) ≤ b+2: b ≤ 4 and k = 2. The outlet vertex u* of u is non-solo with value ≤ b+3. For b = 4 the sum is ≤ 2br+2−1. For b = 3 all inequalities are equalities: every other value is 6, every non-solo y has exactly two neighbours in u, N(u*) = 6, u* misses U, W_2, W_3. At most one neighbour of u* is adjacent to v_3 (four of its ≤ 5 neighbours lie in the sets S_z). Take y ~ u*, y ≁ v_3, with second neighbour z*. A solo z* has a non-solo neighbour, so value ≥ 6 forces N(z*) ≥ 4 and z* misses W_2 or W_3; a non-solo z* has N = 6 and misses both. Then u* → U, z* → W_3 (or z* → W_2, v_2 → W_3), v_3 → u, y → u: finish.
 *b = 2.* Covered y have e(y) = 0, so |S_z| ≤ 1 for covered z. Values of solo z: ≤ 4, or 5 for big z (N = 4, |S_z| = 1). Every y has at most two neighbours in u. Let k be the number of big z. (2.a) becomes C := Σ_{solo, not big}(4−value)+Σ_{γ≥0}γ = ν+k−2. If k > 0, then k ≤ N(v_3) ≤ 4. A y that is non-solo in u is solo in W_3, so y ≁ v_3 (2.4c). Hence, as before, we finish if y has neighbours z_1, z_2 in u such that one misses U and the other misses W_2 or W_3. (†)
 – *ν ≥ 1.* A neighbour y of an extreme vertex has its other neighbour z_1 hitting U, W_2, W_3. A solo z_1 then has N ≤ 2, takes at most one such edge and has value ≤ 3; a non-solo one has γ ≥ 2 and takes at most 4−γ ≤ γ. So 5ν ≤ C ≤ ν+2. Contradiction.
 – *ν = 0.* C = k−2 ≤ 2. u* is non-solo and misses U; let γ* = γ(u*) ≤ C; N(u*) = 4−γ*. For y ~ u* with second neighbour z_1: z_1 hits W_2 and W_3 by (†), and if u* misses one of them, z_1 hits U too. u* has at most 1+γ* edges to W_2∪W_3. If γ* = 0, u* misses one, so as before 4 ≤ C−0 ≤ 2, contradiction. If γ* = 2, nothing is left for the z_1, contradiction with N(u*) = 2. If γ* = 1, the z_1 have total cost ≤ 1 and take 3 edges; the only possibility is one non-solo z_1 with γ = 1, which hits W_2 and W_3 and so (at most two edges) misses U; all three neighbours y_a, y_b, y_c of u* are its neighbours, and N(z_1) = 3. They are isolated in H[B] (0.1). Put u−u*−z_1+y_a+y_b, u* → U and shift, z_1 → B−y_a−y_b, where it has the single neighbour y_c. That graph has maximum degree ≤ 1: HS. Finish. ∎(Proposition U)

## 3. Lemma K, sharpened

**Lemma K⁺.** Let K ⊆ V(H)∖Z have exactly one vertex in each class of some state, and at most p = m−1 edges leaving it. If it has exactly p, suppose also that no vertex of K has p edges leaving K and some vertex has none. Then contradiction.
*Proof.* As Lemma K in `T3-NOTES.md`: colour H−K−z by minimality of r. If K cannot be put back, some i vertices of K have at most i−1 free colours, so at least i(p−i+1) ≥ p pairs (vertex, colour) are blocked, and equality with p holds only for i = 1 (one vertex blocked p times) or i = p (every vertex blocked). ∎

## 4. Order of the states

From here on compare states with at least one accessible high vertex by, in this order:
 (O1) δ = the least distance to ρ of an accessible class with a high vertex: smaller is better;
 (O2) x_2 accessible is better than x_2 not accessible;
 (O3) larger α is better;
 (O4) two accessible high vertices are better than one.
**Suppose such states exist and take a best one.** Sections 5–7 derive a contradiction. By Proposition U there are the following cases: both high vertices are accessible and no other class of A∖{ρ} exists (section 5: α = 3; section 6: α = 2), or exactly one is (section 7).

## 5. Both accessible, α = 3

A = {ρ, W, V}, one high vertex in each of W, V. b = m−3 ≥ 3. B is normal, all good. d⁺(x_2) ≤ 2b+3, d⁺(x_3) ≤ 2b+2, normal d⁺ ≤ b+2.

**5.1. Both classes meet Z.** δ = 1. Let V ∋ x_3. A solo vertex of V hits ρ and W. Normal: value ≤ 2b if solo, ≤ b+2 if not. If x_3 is solo, N(x_3) ≤ 2b and S_{x_3} is a clique: otherwise 1.4 gives a state with x_2 ∈ W still at distance 1 and α ≥ 4, which is better by (O3). So value(x_3) ≤ 3b; x_3 ∉ Z, so V has a normal u ∈ Z. The sum is ≤ 3b+(b+2)+2b(r−2) = 2br+2, so equality holds everywhere: the r−1 vertices other than u have |S| = b (note b+2 < 2b), which leaves b+1 vertices non-solo in V. But u has b+2 neighbours, all non-solo. Contradiction. If x_3 is not solo and x_3 ∉ Z: value ≤ 2b+1 < 3b, contradiction. If x_3 ∈ Z: value ≤ 2b+2, the others ≤ 2b; equality again leaves b+1 non-solo vertices, and x_3 has 2b+2 non-solo neighbours. Contradiction.

**5.2. Only V meets Z** (W → V → ρ), x_3 ∈ W, x_2 ∈ V. δ = 1. A solo vertex of W hits ρ and V. If x_3 is solo, N(x_3) ≤ 2b and S_{x_3} is a clique as in 5.1 (V is not touched). Some v ∈ W misses V. v normal: value ≤ b+1; x_3: ≤ 3b; sum ≤ 2br+1. v = x_3: value ≤ 2b+1, sum ≤ 2br+1. Contradiction.

**5.3. Only V meets Z, x_2 ∈ W, x_3 ∈ V.** δ = 1 because of V. Gains in normal classes keep both high vertices and δ, so they are excluded by (O3) if W and V stay accessible.
*Structure of W.* W∩Z = ∅. Normal vertices of W that hit V have N ≤ b (*hitters*); the q normal ones that miss V have N ≤ b+1 and are not solo. If x_2 misses V, it is not solo and N(x_2) ≤ 2b+2; vertices of B without a neighbour among the r−1−q hitters are at least b(q+1)+1 and have at least two neighbours among x_2 and the q others: 2b(q+1)+2 ≤ 2b+2+q(b+1), so q = 0, but then such a vertex has only one possible neighbour. Contradiction. So x_2 hits V, N(x_2) ≤ 2b+1, q ≥ 1. Let Y be the set of vertices with neighbours only among the q; each has at least two. Then |Y| ≥ br+1−(2b+1)−b(r−1−q) = b(q−1).
 *q ≥ 2 is impossible.* 2b(q−1) ≤ q(b+1), so q(b−1) ≤ 2b: q = 2, or q = 3 and b = 3. For v ≠ v' among the q, {y : N_W(y) = {v,v'}} is a clique: for y ≁ y' in it put W−v−v'+y+y', v → V and a vertex of V∩Z leaves, v' → B−y−y', degree ≤ b−1; all neighbours of v' are non-solo: HS, finish. As e ≤ b−2 on it, it has at most b−1 vertices. For q = 2 it is Y with |Y| ≥ b: contradiction. For q = b = 3, equality: |Y| = 6, two adjacent vertices for each pair, N(v) = 4 for the three. Take one vertex of each pair-class (they are not adjacent), put them into W for v, v', v''; v → V as before; v', v'' → B minus the three. There v', v'' have degree 2, the remaining three vertices of Y have lost their neighbour in Y and gained at most 2: maximum degree ≤ 2 = b−1. HS: finish.
 *So q = 1,* W = {x_2, v, z_1, …, z_{r−2}}. A vertex of B without a neighbour among the z_j is adjacent to x_2 (v is not solo). There are at least br+1−b(r−2) = 2b+1 of these and N(x_2) ≤ 2b+1. So equality: C = N(x_2) has 2b+1 vertices, N(z_j) =: Q_j has b vertices, and B∖C = ⊔Q_j. Vertices of Q_j have neighbours in W only in {z_j,v}. *Q_j is a clique:* S_{z_j} is a clique by 1.3. If q_1 ≁ q_2 in Q_j, choose them so that a full vertex of S_{z_j}, if there is one not adjacent to one of them, is itself in the pair; then every full vertex of S_{z_j}∖{q_1,q_2} is adjacent to one of them. Put W−z_j−v+q_1+q_2, v → V, a vertex of V∩Z leaves, z_j → B−q_1−q_2: HS, finish.
 So Q_j is a b-clique, e = b−1 on Q_j, Q_j is a component of H[B], and its vertices are full: solo in W (so not adjacent to v) and in V. Let R = ∪Q_j.
*Class V.*
 [1] *No normal w ∈ V has S_w ⊇ Q_j.* K = Q_j∪{z_j,w} has one vertex in each class (the b-clique Q_j meets each of the b classes of B once), K∩Z = ∅. Vertices of Q_j have b−1 neighbours in Q_j, and z_j, w, and hit ρ: no leaving edge. z_j and w have b neighbours in Q_j and hit ρ: at most one leaving edge each. 2 ≤ m−2: Lemma K.
 [2] *N(x_3) ⊉ Q_j.* K = Q_j∪{z_j,x_3}; x_3 is solo, so x_3 ∉ Z. z_j has at most one leaving edge, x_3 at most (2b+2)−1−b = b+1 = p−1, vertices of Q_j none. Total ≤ p: Lemma K⁺.
 [3] *For normal z ∈ V, S_z∩R lies in one Q_j.* If z is solo for y_1 ∈ Q_1, y_2 ∈ Q_2: y_1 ≁ v, so z hits W (otherwise y_1 → V, z → W, v → V, a vertex of V∩Z leaves), N(z) ≤ b, and 1.3 gives a gain; W stays accessible by v.
 Let s_j = |Q_j∩N(x_3)|, σ = Σs_j.
 *x_3 ∉ Z.* V has a normal u ∈ Z, not solo; r−2 other normal vertices. Each Q_j needs a normal partner by [2], and two if s_j = 0 by [1]. So by [3] all s_j ≥ 1, and each of the r−2 vertices is the partner z'_j of exactly Q_j∖N(x_3). It hits ρ and W, so N(z'_j) ≤ b, and it has at most s_j neighbours in C. x_3 is solo for a vertex not adjacent to v, so it hits ρ and W: N(x_3) ≤ 2b. So at least (2b+1)−(2b−σ) = σ+1 vertices of C are not adjacent to x_3. Each has a neighbour among the z'_j, because its neighbours in V are among u and the z'_j and u is not solo. But there are at most Σs_j = σ edges from the z'_j to C. Contradiction.
 *x_3 ∈ Z.* x_3 is not solo, so by [1] and [3] each Q_j has at least two normal partners: 2(r−2) ≤ r−1, r = 3, and both normal vertices of V are partners of Q_1. Together they have at most 2b−b = b neighbours in C. But each of the 2b+1 vertices of C has at least one of them as a neighbour. Contradiction. ∎

## 6. Both accessible, α = 2

A = {ρ, V}, x_2, x_3 ∈ V, b = m−2 ≥ 4, δ = 1, B normal, all good. d⁺(x_2) ≤ 2b+1, d⁺(x_3) ≤ 2b, normal d⁺ ≤ b+1. Vertices of Z are not solo. Let q be the number of normal vertices in V∩Z (N ≤ b+1); the other normal ones have N ≤ b. No condition on r is used beyond r ≥ 3, so this settles 3 ≤ r ≤ m−3.

**6.1.** *If x_3 is solo, S_{x_3} is a clique with at most b−1 vertices.* x_3 ∉ Z, N(x_3) ≤ 2b−1. If it is not a clique, 1.4 gives a state with x_2 ∈ V' at distance 1 and α ≥ 3: better by (O3). If it is a b-clique Q, then K = Q∪{x_3} has one vertex in each of the b+1 classes, vertices of Q have no leaving edge, x_3 at most 2b−1−b = b−1 ≤ m−2: Lemma K.
**6.2.** *For normal u ∈ V∩Z let T_u be the set of y with neighbours in V only among x_3 and u. |T_u| ≤ b−1.* Let y ≁ y' be in T_u. If x_3 ∈ Z: V−x_3−u+y+y', x_3 → ρ, u → B−y−y', degree ≤ b−1, all neighbours of u are non-solo: HS, finish. If x_3 ∉ Z: by 6.1 the pair can be chosen so that every full vertex of S_{x_3} outside it is adjacent to one of the two (if a full vertex is adjacent to neither, put it into the pair). u → ρ, x_3 → B−y−y', degree ≤ 2b−3: C1, finish. So T_u is a clique. If it contains a non-solo vertex, e ≤ b−2 there and |T_u| ≤ b−1; otherwise 6.1.
**6.3.** *For normal u ≠ u' in V∩Z the set {y : N_V(y) = {u,u'}} is a clique,* so has at most b−1 vertices: u → ρ, u' → B−y−y', HS.

**6.4 (count).** Let Ω be the set of y ∈ B with no normal neighbour outside Z. |Ω| ≥ br+1−b(r−2−q) = b(q+2)+1. Only vertices of S_{x_2}, S_{x_3} have one neighbour in V.
 *x_2 ∈ Z.* 2|Ω|−|S_{x_3}| ≤ N(x_2)+N(x_3)+q(b+1). If x_3 ∉ Z, the right side is ≤ 4b+q(b+1), so q(b−1)+2 ≤ |S_{x_3}| ≤ b−1, so q = 0; then every y ∈ Ω is adjacent to x_3 (x_2 is not solo), 2b+1 ≤ N(x_3). Contradiction. If x_3 ∈ Z, S_{x_3} = ∅ and the right side is ≤ 4b+1+q(b+1). Contradiction.
 *x_2 ∉ Z.* N(x_2) ≤ 2b. Ω' = Ω∖N(x_2) has at least bq+1 vertices, with neighbours only among x_3 and the q. If q = 0, then x_3 ∈ Z and Ω' = ∅: contradiction. If q = 1, Ω' ⊆ T_u: contradiction with 6.2.
 q ≥ 2, x_3 ∈ Z: all of Ω' has two neighbours, 2(bq+1) ≤ 2b+q(b+1), so q = 2 and equality: |Ω'| = 2b+1, every vertex has exactly two neighbours, x_3 is adjacent to 2b of them, so |T_u|+|T_{u'}| = 2b. Contradiction with 6.2.
 q ≥ 2, x_3 ∉ Z: 2(bq+1)−|S_{x_3}| ≤ 2b−1+q(b+1), so q(b−1) ≤ 2b−3+(b−1), q = 2. Let a = |S_{x_3}|, c, c' the numbers with neighbours {x_3,u}, {x_3,u'}, f the number of the others (adjacent to both u and u'). a+c, a+c' ≤ b−1 (6.2), c+c'+2f ≤ 2(b+1). So |Ω'| = a+c+c'+f ≤ a+½(c+c')+b+1 ≤ 2b. Contradiction. ∎

## 7. Exactly one high vertex accessible

Let w be the high vertex in A, W its class, x the high vertex in B.

**7.1. α = 2 is impossible** (for any state, best or not). A = {ρ,W}. e(x_3) ≤ 2b−2, so if x = x_3 every y is good. If x = x_2, e(x_2) ≤ 2b−1 and at most one y is bad:
 (6.a) *Let e(x) ≤ 2b−1. At most one y ∈ B is bad, it is normal, and y ≁ x.* B−x is normal. If y is bad, e(x) = 2b−1, y ≁ x, and C3 describes B−y. If y' is bad too, it has degree b−1 ≥ 1 in B−y; take a neighbour q of it there. q ≁ x and q has degree b−1 in B−y (C3), and by C3 for B−y' also b−1 in B−y', hence b in B: contradiction.
 Let β ≤ 1 be the number of bad y (β = 0 if x = x_3), ζ the number of normal vertices in W∩Z. Vertices of Z are solo only for bad y. Normal vertices outside Z have N ≤ b.
 *w ∈ Z.* A good y with no neighbour among the r−1−ζ normal vertices outside Z has at least two neighbours in w and the ζ others. So br+1 ≤ b(r−1−ζ)+½(N(w)+ζ(b+1)+β), and N(w)+β ≤ 2b+1 in both cases. This gives 1+ζ(b−1) ≤ 0. Contradiction.
 *w ∉ Z,* so ζ ≥ 1. ζ = 1: a good y is adjacent to w or to a normal vertex outside Z, so br+1 ≤ N(w)+b(r−2)+β, and N(w)+β ≤ 2b. Contradiction. ζ ≥ 2: br+1 ≤ N(w)+b(r−1−ζ)+½(ζ(b+1)+β), i.e. b+1+½ζ(b−1) ≤ N(w)+½β. If w = x_3, N(w) ≤ 2b−1, contradiction. If w = x_2, β = 0, N(w) ≤ 2b: ζ = 2 and equality. So the two normal vertices u, u' ∈ Z have the same b+1 neighbours in B; call this set Y; its vertices have no other neighbour in W. Let y ≁ y' be in Y: put W−u−u'+y+y', u goes to ρ, u' to B−y−y', where it has degree b−1. If x_3 ∉ Y, then x_3 ≁ u', e(x_3) ≤ 2b−2 and such y, y' exist (e ≤ b−2 on Y by (0.1)): C1, finish. If x_3 ∈ Y, e(x_3) ≤ 2b−3. If some y ∈ Y is not adjacent to x_3, take the pair x_3, y: HS. Otherwise take y ≁ y' in Y∖{x_3} (b vertices with e ≤ b−2); x_3 has degree ≤ 2b−3−2+1. C1: finish. ∎

**7.2. α ≥ 3.** *Neighbours of x.* Let i ∈ A∖{ρ} contain exactly one neighbour z of x, z ≠ w. B−x is normal, so x is good. z hits every class that reaches ρ avoiding i. If z misses some other class X of A, put x → i, z → X (X is the new class of size r+1) and colour B−x. Otherwise N(z) ≤ b and z goes into a free class of an equitable colouring of B−x. In the new state i' = i−z+x reaches ρ by the old shortest path of i, and every class that reached ρ avoiding i still does.
 – If i ≠ W and W does not reach ρ avoiding i, dist(i') < dist(W): better by (O1).
 – Otherwise both high vertices are accessible now, and (O1) has not become worse (if the shortest path of W used i, then i' is nearer than W was). If x = x_2, this is better by (O2). If x = x_3, Proposition U leaves two possibilities: *(E1)* i ≠ W and the classes reaching ρ avoiding i are exactly ρ and W; or *(E2)* i = W and only ρ reaches ρ avoiding W. In (E1) α ≥ 4, since for α = 3 the new state is better by (O4).
 So for x = x_2: x is non-solo in every normal class of A∖{ρ}, and if it has one neighbour in W, this is w. Hence e(x_2) ≤ (2m−3)−1−1−2(α−2) = 2b−1. For x = x_3, (E1) can hold for at most one class i_0 (of two such classes each would need the other). Hence e(x_3) ≤ (2m−4)−1−2(α−1)+2 = 2b−1, and
 (7.a) *without (E1), (E2):* e(x_3) ≤ 2b−2, with equality only if x_3 has exactly two neighbours in each normal class; and e(x_2) = 2b−1 only if x_2 has exactly two neighbours in each normal class.
 By (6.a) at most one y ∈ B is bad, call it y*, and none if e(x) ≤ 2b−2.

**7.3. Choice of D.**
 – *(E1):* all classes other than ρ, W, i_0 need i_0; they are normal and there is one. D = a minimal cut of A inside T_A(i_0), M = {U}.
 – *(E2), not (E1):* all classes other than ρ, W need W; D = a minimal cut inside T_A(W), M = {U}.
 – *Neither:* if A has a minimal cut D_0 ≠ {W}, D = D_0∖{W}, M = {U}∪(D_0∩{W}). Otherwise {W} is the only minimal cut, P = A∖{W} is connected, P ≠ {ρ}, D = T_P(U) a minimal cut of P, M = {U,W}; i ∈ D is *blocked* iff O(W) = {i}. At most one class u is blocked; then fix v ∈ W missing u, and dist(W) = dist(u)+1.
 D is normal, t = |D|, non-solo z ∈ ∪D have N(z) ≤ b+t+1. x is non-solo in every class of D (in (E1), (E2) because W reaches ρ avoiding i ∈ D together with a normal class, or α = 3 and (O4)). In (E1), (E2) W has an arc to ρ.
 If u is blocked and z ∈ u is solo for a good y, z hits P∖{u}, and hits W if y ≁ v; a good normal y ~ v is non-solo in W (as 2.4). Call (z,y) covered if z ∈ u, y ~ v.

**7.4 (double replacement).** *Let i ∈ D, not in case (E1), (E2). Let x have exactly two neighbours z, z' in i, y ∈ S_z normal, y ≁ x, N(z) ≤ b+1, and let z hit every class of A∖{i} that reaches ρ avoiding i. Suppose at most one full vertex of S_z∖{y} is not adjacent to y. Then contradiction.*
*Proof.* B−x−y+z has br vertices; z has degree ≤ b−1 there, and at most one vertex has degree b ≤ 2b−2: C1 gives an equitable colouring. i'' = i−z−z'+x+y. If z' misses a class that reaches ρ avoiding i: z' goes there and starts a shift: finish. If i = u and z' misses only W: z' → W, which becomes the class of size r+1. Otherwise N(z') ≤ b, and z' has at most b−1 neighbours in B−x−y+z, so it has a free class. In both cases we have a state. The outlet vertex of i is neither z nor z'. So i'' ∋ x is accessible with dist(i'') ≤ dist(i). If i = u, dist(u) < dist(W): better by (O1). If i is not blocked, W is still accessible, so both are: better by (O2) if x = x_2; if x = x_3, against Proposition U for α ≥ 4, better by (O4) for α = 3. ∎

**7.5.** *Let z ∈ i ∈ D, and let S°_z be the set of good vertices in S_z. If i is not blocked, S°_z is a clique. If i = u, the set of y ∈ S°_z with y ≁ v is a clique, and if z misses W, S°_z is a clique.*
*Proof.* Let y_1 ≁ y_2 be in the set in question. Neither is x.
 (i) *Gain.* Suppose z misses no class of A, so N(z) ≤ b. By 1.3 with y_1 or y_2, all of A stays accessible (for i = u by v), and w too. The new state is better by (O3) unless dist(W) has grown. This can only happen if every shortest path of W uses i. Take one, let π be the class before i on it and v' ∈ π a vertex missing i; the path survives if y_1 ≁ v'. So y_1, y_2 ~ v'. For i = u, π = W, v' = v and there is nothing left to prove. In (E1), (E2) W has an arc to ρ and we are done.
 (ii) *What is left:* i not blocked and y_1, y_2 ~ v', or i = u, z misses W, and y_1, y_2 ~ v; in both cases for every non-adjacent pair of S°_z. A good y ~ v' is non-solo in π (else 1.1 for v': i reaches ρ avoiding π), so e(y_1), e(y_2) ≤ b−2. A good full q ∈ S_z is not adjacent to v' (it is solo in π), so it is adjacent to y_1 and y_2. So the only full vertex of S_z that may be adjacent to neither is y* (*exceptional full vertex*). If y* occurs, e(x) = 2b−1, x = x_2 or we are in (E1)/(E2), so x = x_2; and y* ≁ x.
 Let g = e(x)+[z~x]−[y_1~x]−[y_2~x], the degree of x in G_0 = B−y_1−y_2+z. N(z) ≤ b+1, so z has degree ≤ b−1 in G_0. All other vertices are normal in G_0, except that y* may have degree b.
 (iii) *z ~ x, some y_j ≁ x, x has exactly two neighbours in i:* contradiction by 7.4.
 (iv) *g ≤ 2b−2.* If y* is not exceptional: C1 and 1.2, finish. If it is, e(x) = 2b−1; for b ≥ 3 C2 (2b−2 and b ≤ 2b−3): finish. For b = 2, e(y_j) ≤ 0, so y_j ≁ x and g ≥ 2b−1.
 (v) *g ≥ 2b−1 and not (iii).* If e(x) = 2b−1, x has exactly two neighbours in i, so z ≁ x and y_1, y_2 ≁ x. If e(x) = 2b−2, then z ~ x, y_1, y_2 ≁ x and x has at least three neighbours in i, so x = x_2 by (7.a). In both cases x = x_2, y_1, y_2 ≁ x, g = 2b−1. If y* is exceptional, replace y_1 by y* in what follows (y* ≁ x, y* ≁ y_2, still g = 2b−1, and all good full vertices of S_z are adjacent to y_2). So G_0 is normal except for x. If it has an equitable colouring, 1.2 finishes. Otherwise C3: the set 𝓡 of non-neighbours of x in G_0 has b(r−2) vertices, all of degree b−1, with all neighbours in 𝓡.
 Colour B−y_1+z as follows. 𝓡: HS, b classes of size r−2. x and y_2 (not adjacent) form one more class; the 2b−1 neighbours of x in G_0 have degree ≤ b−2 among themselves, so by HS they split into b−1 classes of sizes 2, …, 2, 3. y_2 has at most e(y_2)+1 ≤ b−1 neighbours in 𝓡∪{z}, so some class of 𝓡 has none; join it to {x,y_2}. Join the others arbitrarily. Class sizes r, …, r, r+1. With i' = i−z+y_1 this is a state, and y_2 misses i', so x_2 is accessible, at distance ≤ dist(i)+1. For i = u this is dist(W), so (O1) is not worse and (O2) is better. For i not blocked, we are in the situation of (i), where i is on a shortest path of W, so again dist(i)+1 ≤ dist(W), and (O2) is better. ∎

**7.6. Counting.** b ≥ 2.
 *Some i ∈ D is not blocked.* If b ≥ t+1, half count in i: a z that is solo for a good vertex has N(z) ≤ b, value ≤ 2b; a z that is solo for no good vertex has value ≤ b+t+1 ≤ 2b, or one more if it is solo for y*. Sum ≤ 2br+1. Contradiction. So b ≤ t. Clique count: Y = good normal vertices, |Y| ≥ br−1; G = pairs (z,y), y ∈ S°_z, without the covered ones. A y that loses u is non-solo in W ∉ D, so it is still in at least t−b+1+e(y) pairs. The outlet vertex of each class of D has G_z = ∅. So t(br−1) ≤ b·t(r−1), b ≤ 1. Contradiction.
 *D = {u}, u blocked.* If b = 1 = t the clique count applies; b ≥ 2. Half count in u: if z hits W, value ≤ 2b as before. If z misses W, S°_z is a clique of vertices with e ≤ b−2 (7.5), N(z) ≤ b+1, so N(z)+|S°_z| ≤ 2b. If z is solo for no good vertex, N(z) ≤ b+2 ≤ 2b. One of these may be solo for y* too. Sum ≤ 2br+1. Contradiction. ∎

**So in every state both high vertices are in B.** (7.b)

## 8. Both high vertices in B

All classes of A are normal. x_2 ∈ X_j, x_3 ∈ X_k (colour classes in B, possibly equal). Take α maximum over all states.

**8.1.** *No state with α maximum has X_0 ∈ {X_j,X_k}.*
*Proof.* Say x_2 ∈ X_0 (the case x_3 ∈ X_0 is the same with the two vertices considered in the other order). B−x_2 is equitably coloured by the state itself, so x_2 is good. If x_2 has exactly one neighbour z in some i ∈ A∖{ρ}, the move at the start of 7.2 works (z misses a class X: z → X; otherwise N(z) ≤ b, free class in B−x_2) and makes x_2 accessible, against (7.b). So x_2 has at least two neighbours in each class of A∖{ρ}, and e(x_2) ≤ (2m−3)−1−2(α−1) = 2b−2. Then B−x_3 is equitably colourable (C1), and in the same way e(x_3) ≤ 2b−3. By C1 and C2 every y ∈ B is good. Let D = T_A(U) be a minimal cut of A; all its classes are normal, and A∖{i} is connected for i ∈ D. A solo z hits A∖{i}, N(z) ≤ b, S_z is a clique (1.3, α maximum), x_2, x_3 are not solo. Non-solo z: N(z) ≤ b+t. If t ≤ b, all values are ≤ 2b: contradiction with the half count. If t > b: clique count with Y = the br−1 normal vertices and at most t(r−1) solo z: b ≤ 1. Contradiction. ∎

**8.2.** Let 𝒦 be the set of classes contained in B from which X_j or X_k can be reached by arcs between classes contained in B (including X_j, X_k), B° the union of the other classes in B, b° = b−|𝒦|.
 – X_0 ⊆ B°: otherwise shift along the path; the class of size r+1 then contains x_2 or x_3, and A is unchanged: against 8.1. So |B°| = b°r+1, b° ≥ 1.
 – B° is normal; every y ∈ B° hits every class of A and of 𝒦, so its degree in B° is at most b°−1, and B°−y is equitably b°-colourable.
 – Every vertex of a class of 𝒦 hits every class of A.
 Below N°(z), S°_z refer to B°. (0.1) and (0.2) hold for A∪𝒦, b°, B° instead of A, b, B.
 *Arrival.* If a sequence of moves gives a colouring in which X_j or X_k has size r+1 and still contains its high vertex, all other classes have size r, and all classes of A are still accessible, we have a contradiction with 8.1.
 Among the states with α maximum take one with |𝒦| maximum.

**8.3.** *𝒦 = {X_j,X_k}.* Suppose 𝒩 = 𝒦∖{X_j,X_k} ≠ ∅; these classes are normal. Add a formal class ρ' with arcs from X_j and X_k. If T(U) ≠ ∅ for some U ∈ 𝒦 (cuts with respect to ρ' in 𝒦∪{ρ'}), let D be a minimal one and M = {U}; it does not contain X_j, X_k. Otherwise let D = 𝒩, M = {X_j,X_k}. Then for i ∈ D every other class of 𝒦 reaches X_j or X_k avoiding i, and vertices of ∪D hit all classes of A and all classes of 𝒦∖(D∪M), |M| ≤ 2. If z ∈ i ∈ D is solo for y ∈ B°, z hits all of 𝒦∖{i}: otherwise y → i, z → X, shift to X_j or X_k, colour B°−y: arrival. So N°(z) ≤ b°, and S°_z is a clique: otherwise a gain (1.3) in B° leaves A unchanged and adds the class of y_2 to 𝒦. Non-solo z: N°(z) ≤ b°+t+1. As in 2.1 (no gap, since |M| ≤ 2): b° ≤ t by the half count, and b° ≤ t contradicts the clique count. ∎

**8.4.** Let D = T_A(U) be a minimal cut of A, M = {U}∪{X_j,X_k}, |M| ≤ 3. Repeat 2.1 with A∪𝒦, b°, B° for A, b, B and {X_j,X_k} for 𝓗:
 – If z ∈ i ∈ D is solo for y ∈ B°, z hits A∖{i} (1.1; colour B°−y) and X_j, X_k: if z misses X_j, then y → i, z → X_j is an arrival (A∖{i} is connected and i' keeps its outlet vertex).
 – S°_z is a clique: otherwise a gain increases α.
 – In the gap case the exchange in (ii) uses a path from U to ρ inside A∖D, so it is a finish. (v may be x_2 or x_3; it moves into i, and B°−y is not affected.)
 So 2.1 gives a contradiction. ∎

This proves Rooted₃(r,m) for m ≥ 6, and with the results quoted at the beginning the theorem.

## 9. Where to attack this proof

1. The exchanges in which a vertex enters B: the neighbours gain a degree (section 1, Warning). A first version of this proof overlooked it; 1.2, 2.7(2.c), 5.3, 6.2 and 7.4–7.5 are the places where it matters.
2. 7.5 (v), the only place where the exceptional structure C3 is used to build a colouring.
3. 2.8, b = 2, the longest case analysis. The counting is checked by an integer program (`search/counts6.py`), which also shows that the last exchange there is necessary.
4. The order (O1)–(O4): each "better" must be checked against all earlier criteria.

What was checked by computer (none of it is used in the proof): the counts in 2.1, 2.8, 5, 6, 7.1 (`counts6.py`); Rooted₃(3,6) for one placement and random states for m = 6, 7 (`README-V5.md`).
