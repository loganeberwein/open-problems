> **Unrefereed written proof.** The theorem itself is also formalised in Lean, as stated below; the written text has not been refereed. See [README.md](README.md).

# BKT(r,4) for every r: full proof

Every step is numbered so that it can be attacked separately. Nothing here uses a certificate for r ≥ 3. In fact the argument shows that a smallest counterexample has **r ≤ 2**, not only r ≤ 4, and r ≤ 2 is known.

Overlap with prior work: the case r = 3 (all m) is due to Li and Zhang, arXiv:2612.07708.

The theorem is formalised in Lean: `CliqueFactors.Cert.rootedFour` and `CliqueFactors.Cert.bkt_four` (`lean/CliqueFactors/Two/AllR.lean`, `Cert/AllR.lean`). The scripts mentioned at the end are computer checks, not part of the Lean proof.

## 0. Statement and what is assumed

**Rooted(r,4).** H is a graph with 3r+1 vertices; Z ⊆ V(H), Z ≠ ∅; x_2, x_3, x_4 are distinct vertices. Put β(x_2) = 4, β(x_3) = β(x_4) = 3, β(v) = 2 otherwise. Assume

(D) d_H(v) ≤ β(v) for v ∉ Z and d_H(v) ≤ β(v)+1 for v ∈ Z;
(C) H has a proper 3-colouring with class sizes r+1, r, r.

Then H−z has a proper 3-colouring with all classes of size r ("H−z is *equitable*"), for some z ∈ Z.

Used from elsewhere:
- **(HS)** Hajnal–Szemerédi (Lean: `hs_all`).
- **(R)** Theorem R at m = 4: Rooted(r,4) ⇒ BKT(r,4), every r ≥ 2 (Lean: `bkt_four_of_rooted`).
- **(B)** Rooted(1,4), Rooted(2,4) (Lean: `rooted1`, `rooted2`). By hand: r = 1 is trivial (delete a vertex of Z: the 3-colouring by singletons is proper whatever the edges). r = 2: join a new vertex x_1 to V(H)∖Z. This graph F on 8 vertices has d(x_1) ≤ 6 and satisfies BKT(2,4), which is the known case r = 2 (Chvátal's theorem), so its complement has a perfect matching; the partner z of x_1 is in Z.

**Theorem.** Rooted(r,4) holds for every r ≥ 1. Hence BKT(r,4) holds for every r ≥ 2.

Suppose not. Fix a counterexample (H, Z, x_2, x_3, x_4) with r least. By (B), **r ≥ 3**. "High" means one of x_2, x_3, x_4; "normal" means any other vertex. Labels may be moved to other vertices when a high vertex is removed; that only weakens (D).

**0.1.** A *state* is a colouring as in (C); X_0 is the class of size r+1. No state has Z ∩ X_0 ≠ ∅: delete such a vertex. So Z meets a class of size r.
**0.2.** For classes P ≠ Q write P → Q if some vertex of P has no neighbour in Q. A class of size r is *accessible* if it meets Z, or if P → Q with Q accessible. If X_0 → Q with Q accessible, H−z is equitable for some z ∈ Z: move the witnesses along the path and delete a vertex of Z from the last class. (There are only two classes of size r, so a path has at most two arcs. If X_0 → W → U with U∩Z ≠ ∅, the witness w ∈ W of W → U moves to U, the witness of X_0 → W moves to W, and a vertex of Z∩U is deleted. The witness entering W has no neighbour in W, so W stays independent.) So in a counterexample every vertex of X_0 has a neighbour in each accessible class.
**0.3.** For y outside a class P and z ∈ P, z is *solo* for y if z is the only neighbour of y in P. Then P−z+y is independent. Each y has at most one solo partner in P.

## 1. Lemma A: in every state exactly one class of size r is accessible

At least one is, by 0.1. Suppose both, X and Y, are. By 0.1 and 0.2 each y ∈ X_0 lies outside Z and has neighbours in X and in Y. Hence:

**1.1.** A normal y ∈ X_0 has exactly one neighbour in X and one in Y (d ≤ 2). x_3, x_4 ∈ X_0 have at least two neighbours in at most one of X, Y (d ≤ 3). x_2 ∈ X_0 has d ≤ 4.
For P ∈ {X, Y} let b_P be the number of y ∈ X_0 with at least two neighbours in P. These y are high.

### 1A. Both X and Y meet Z

**1.2.** If z ∈ X is solo for y ∈ X_0, then z ∉ Z: otherwise X−z+y, Y, X_0−y is an equitable colouring of H−z.
**1.3.** And z has a neighbour in Y: otherwise take v ∈ Y∩Z; X−z+y, Y+z−v, X_0−y is one of H−v.
**1.4.** If the neighbours of z in X_0 are exactly y, y' and z is solo for both: take v ∈ X∩Z (v ≠ z by 1.2); X−z+y+y'−v, Y, X_0−y−y'+z is an equitable colouring of H−v. (y, y' are non-adjacent, both in X_0; z has no other neighbour in X_0.) So this does not happen.
**1.5.** So a normal solo z ∈ X has exactly one neighbour in X_0 (d ≤ 2, one neighbour in Y), and x_3 or x_4 in X, having at most two neighbours in X_0 when solo, is solo for at most one vertex. The same holds with X and Y exchanged.
**1.6.** Let P ∈ {X, Y} with x_2 ∉ P. The r+1−b_P vertices y with one neighbour in P have distinct solo partners by 1.5. A vertex of P∩Z is not solo for anyone. So r+1−b_P ≤ r−1, that is b_P ≥ 2, and P has at most b_P−1 vertices that are not solo.
**1.7.** *x_2 ∉ X∪Y.* Then b_X, b_Y ≥ 2, while by 1.1 b_X+b_Y ≤ 2+1+1. So b_X = b_Y = 2, all three high vertices are in X_0, and x_2 has at least two neighbours in X. X is normal and has at most one non-solo vertex, so x_2 is adjacent to a normal solo z ∈ X. By 1.5 z is solo for x_2, but x_2 has two neighbours in X. Contradiction.
**1.8.** *x_2 ∈ X* (or Y, by symmetry). Then b_Y ≥ 2 forces x_3, x_4 ∈ X_0 with at least two neighbours each in Y, b_Y = 2. Y is normal with at most one non-solo vertex; as in 1.7 x_3 is adjacent to a normal solo vertex that is not solo for it. Contradiction.

### 1B. Only one of them, U, meets Z; the other is W, and W → U

Let v_1 ∈ W be any vertex without a neighbour in U. W∩Z = ∅.

**1.9.** If z ∈ W is solo for y ∈ X_0, then z has a neighbour in U: otherwise take u ∈ U∩Z; W−z+y, U+z−u, X_0−y colours H−u. So no v_1 is solo.
**1.10.** If z ∈ W has exactly the neighbours y, y' in X_0 and is solo for both: W−z+y+y'−v_1, U+v_1−u, X_0−y−y'+z colours H−u (v_1 ≠ z by 1.9). So this does not happen.
**1.11.** *Claim: x_2 ∈ W.* Suppose not. As in 1.5, 1.6 (with v_1 in place of the vertex of Z), each solo z ∈ W is solo for one vertex only, a normal one has no other neighbour in X_0, b_W ≥ 2, and at most b_W−1 vertices of W are not solo.
 - *b_W = 3.* All high vertices are in X_0 and W is normal. Each has two neighbours in W, none of them solo (a normal solo z sees only the vertex it is solo for). At most two vertices of W are not solo, so both are adjacent to x_2, x_3, x_4. But W∩Z = ∅, so normal vertices of W have degree ≤ 2. Contradiction.
 - *b_W = 2.* The only non-solo vertex of W is v_1. Two high vertices h, h' ∈ X_0 have two neighbours each in W. Their neighbours in W are v_1 or solo vertices that see more than their own y, and those are high. The only remaining high vertex is t; so t ∈ W is solo, t ∈ {x_3, x_4}, and h, h' are both adjacent to t. Then t has a neighbour in U (1.9), its own y, h and h': degree 4 > 3. Contradiction.

**1.12.** So x_2 ∈ W, and vertices of X_0 with two neighbours in one class are among x_3, x_4.
**1.13.** If z ∈ U is solo for y, then z ∉ Z (as 1.2). If moreover z has no neighbour in W, then y is adjacent to every v_1: otherwise W−v_1+z, U−z+y+v_1−u, X_0−y colours H−u, where u ∈ U∩Z, u ≠ z. As v_1 is not solo (1.9), y has two neighbours in W, so y ∈ {x_3, x_4}.
**1.14.** If z ∈ U has exactly the neighbours y, y' in X_0 and is solo for both: U−z+y+y'−u, W, X_0−y−y'+z colours H−u. So this does not happen.
**1.15.** Every z ∈ U is solo for at most one vertex. If z has a neighbour in W it has at most one neighbour in X_0 if normal and at most two if z ∈ {x_3, x_4}; use 1.14. If z has no neighbour in W and is solo for two vertices, these are x_3 and x_4 by 1.13; then z is normal, d(z) ≤ 2, and 1.14 applies.
**1.16.** U∩Z ≠ ∅ is not solo, so as in 1.6 b_U ≥ 2. Hence x_3, x_4 ∈ X_0 have two neighbours each in U and, by 1.1, one in W. U is normal (x_2 ∈ W) and has at most one non-solo vertex. By 1.13 every solo z ∈ U has a neighbour in W, so it sees only the vertex it is solo for. So x_3 has at most one neighbour in U. Contradiction. ∎

(Machine check of the finite content: `search/lemA.py`, r = 2..7, 764 cases, none survives; if the bound of x_4 is raised by one, some do.)

*Correction.* The version of 1.11 in the previous package overlooked the case b_W = 2 with a solo high vertex t in W. The case is closed above; the statement did not change.

## 2. Set-up for the rest

By Lemma A every state has exactly one accessible class V, and V∩Z ≠ ∅. Let X_0, X_2 be the others and B = X_0∪X_2, |B| = 2r+1.

**2.1.** B∩Z = ∅ and every y ∈ B has a neighbour in V (else the class of y meets Z or has an arc to V).
**2.2.** For y ∈ B let e(y) be its degree in B. e(y) ≤ β(y)−1: 1 for normal y, 2 for x_3, x_4, 3 for x_2.
**2.3.** V is chosen, over all states, with w(V) maximum, where x_2 has weight 2, x_3 and x_4 weight 1, normal vertices 0.

**2.4 (gain).** Suppose V' ∌ y_2 is an independent r-set with V'∩Z ≠ ∅, V(H)∖V' has a proper 2-colouring with sizes r+1, r, and y_2 has no neighbour in V'. Contradiction: in this state V' is accessible and the class of y_2 has an arc to V', against Lemma A or 0.2.
**2.5 (finish).** If V' is an independent (r+1)-set with V'∩Z ≠ ∅ and V(H)∖V' has a proper 2-colouring with sizes r, r: contradiction by 0.1.

**2.6 (removal).** Let K = {k_1,k_2,k_3} be a triangle in H, disjoint from Z, with at most two edges leaving K. Contradiction.
*Proof.* K meets each class of the state once. H−K has 3(r−1)+1 vertices, the state restricts to class sizes r, r−1, r−1, Z is untouched, degrees do not grow. As r−1 ≥ 1 and r is least, some z ∈ Z has H−K−z equitable. Put K back. A vertex k_i is blocked from a colour only by an edge leaving K, so at most two of the nine pairs (k_i, colour) are blocked. A set of i of the k's with fewer than i free colours in total would need at least i(3−i+1) ≥ 3 blocked pairs. By Hall's theorem the k's get distinct free colours; then H−z is equitable. ∎

## 3. x_2 ∈ B has at least two neighbours in V, and other high vertices of B are solo-partnered only with high vertices

**3.1 (good vertices).** If H[B−y] has maximum degree ≤ 2, y ∈ B, then B−y has a proper 2-colouring with sizes r, r.
*Proof.* B is bipartite (the state), so the components of H[B−y] are paths and even cycles. Even ones are balanced. |B−y| = 2r is even, so the number of paths with an odd number of vertices is even; colour half of them with the larger side in the first class. ∎
**3.2.** For g ∈ B let z ∈ V be its only neighbour in V, and let B−g have a proper (r,r)-colouring. Then z ∉ Z, else V−z+g and that colouring show that H−z is equitable.
**3.3.** Let x_2 ∈ B. Then x_2 has at least two neighbours in V.
*Proof.* Otherwise let z be the only one. H[B−x_2] has maximum degree ≤ 2 by 2.2, so 3.1 and 3.2 apply: z ∉ Z. Put V' = V−z+x_2; it contains a vertex of Z.
 (i) If z has no neighbour in one class of the colouring of B−x_2, put z there: a state with accessible V' and w(V') ≥ w(V)−1+2, against 2.3.
 (ii) Otherwise z has at least two neighbours in B−x_2, so z is x_3 or x_4, d(z) = 3, and z has exactly one neighbour in each class, c and c'. Only one high vertex other than x_2 and z exists, so we may take c normal. Put z into the class of c instead of c. If c has no neighbour in V', V'+c contradicts 2.5. If it has one, then this and z are all its neighbours (d(c) ≤ 2 as c ∉ Z), so c can go to the other class; again a state with larger w. ∎
**3.4.** So e(x_2) ≤ 2 if x_2 ∈ B, H[B] always has maximum degree ≤ 2, and **every y ∈ B is good**, i.e. B−y has a proper (r,r)-colouring (3.1).
**3.5.** No z ∈ Z∩V is solo for a vertex of B (3.2).
**3.6.** If x_i ∈ B (i = 3, 4) is solo-partnered with z ∈ V, then z is high.
*Proof.* z ∉ Z. If z is normal, it has at most one neighbour in B−x_i, so it can be put into a class of the (r,r)-colouring; V−z+x_i has larger w. ∎

## 4. Values

For z ∈ V let N(z) be its neighbours in B and value(z) = |N(z)| + #{y : z solo for y}.

**4.1.** z normal, z ∈ Z: value ≤ 3 (3.5, d ≤ 3).
**4.2.** z ∉ Z, z solo for y_1 ≁ y_2, and N(z)−y_1 misses a class of an (r,r)-colouring of B−y_1: contradiction. Put z into that class, V' = V−z+y_1, and use 2.4 with y_2: its only neighbour in V was z.
**4.3.** z normal, z ∉ Z: value ≤ 3.
*Proof.* |N(z)| ≤ 2. If value = 4, N(z) = {y, y'}, both solo. If y ≁ y', 4.2 applies (one neighbour left, two classes). So y ~ y'. By 3.3 and 3.6 neither is high. Then d(y), d(y') ≤ 2 are used up and {z, y, y'} is a triangle component disjoint from Z, against 2.6. ∎
**4.4.** z ∈ {x_3, x_4} ∩ V. If z ∈ Z, value ≤ 4. If z ∉ Z, value ≤ 4, or value = 5 and z is solo for the other one of x_3, x_4, which is in B.
*Proof.* z ∉ Z: |N(z)| ≤ 3. Suppose z is solo for y_1 ≁ y_2. Take an (r,r)-colouring of B−y_1; at most two neighbours of z are left. If a class has none, 4.2. Otherwise each has one, and y_2 is alone in its class. Put z there instead of y_2; V' = V−z+y_1; y_2 has no neighbour in V', so V'+y_2 contradicts 2.5 (V'∩Z ≠ ∅ as z ∉ Z). So the vertices z is solo for are pairwise adjacent; B is bipartite, so there are at most two, and value ≤ 5. If value = 5 they are y ~ y' and |N(z)| = 3. If both are normal, then d(y) = d(y') = 2 is used up and {z,y,y'} is a triangle disjoint from Z with one leaving edge, against 2.6. So one is high, and not x_2 by 3.3. ∎
**4.5.** x_2 ∈ V.
 (a) x_2 ∈ Z: value ≤ 5.
 (b) x_2 ∉ Z, B contains no high vertex: value ≤ 5.
 (c) x_2 ∉ Z, exactly one of x_3, x_4 in B: value ≤ 5, or value = 6 and x_2 is solo for that vertex.
 (d) x_2 ∉ Z, x_3, x_4 ∈ B: value ≤ 7.
*Proof.* (a) 3.5 and d ≤ 5. Now x_2 ∉ Z, |N(x_2)| ≤ 4. Suppose x_2 is solo for y_1 ≁ y_2, and take an (r,r)-colouring of B−y_1. At most three neighbours of x_2 are left, so some class C has at most one. None: 4.2. Let c be the only one, C' the other class, V' = V−x_2+y_1, and put x_2 into C instead of c.
 - (i) c has no neighbour in V': V'+c contradicts 2.5. This includes c = y_2.
 - (ii) c has a neighbour in V' and is normal: with x_2 its two edges are used up, so it can go to C'. Then 2.4 with y_2.
 - (iii) c has a neighbour in V' and is high, c ∈ {x_3, x_4}: d(c) ≤ 3, so c has at most one neighbour in C'. None: put c into C', 2.4. One, c_1: put c into C' instead of c_1. If c_1 has no neighbour in V', V'+c_1 contradicts 2.5 (this includes c_1 = y_2). If c_1 is normal, its edges to c and into V' are all, so it can go to C−c+x_2, and 2.4 applies. If c_1 is high, then x_3, x_4 ∈ B and x_3 ~ x_4.
So in cases (b), (c) the vertices x_2 is solo for are pairwise adjacent, at most two, and value ≤ 6. If value = 6 they are y ~ y' and |N(x_2)| = 4; if both are normal, {x_2, y, y'} is a triangle disjoint from Z with two leaving edges, against 2.6. This gives (b) and (c).
(d) Suppose value = 8: N(x_2) has four vertices, all solo. By the above, for all y_1 ≁ y_2 in N(x_2) and every (r,r)-colouring of B−y_1 case (iii) occurs with c_1 high. So c ∈ {x_3, x_4} ∩ N(x_2), say c = x_3, c_1 = x_4, x_3 ~ x_4. x_3 is solo for x_2 only, so its neighbour in V' is y_1: x_3 ~ y_1. As e(x_3) ≤ 2, the neighbours of x_3 in B are y_1 and x_4. N(x_2) = {y_1, x_3, p, p'}; at least one of p, p' is not x_4, say p. Then p ≁ x_3. y_1 ≠ x_3 and, since c_1 = x_4 lies in B−y_1, y_1 ≠ x_4; so y_1 is normal, its only neighbour in B is x_3, and p ≁ y_1. Colour B−p. x_3 and y_1 are in different classes and p' is in one of them, so one of x_3, y_1 is the only neighbour of x_2 in its class; it is not adjacent to p, so it has no neighbour in V−x_2+p. This is case (i). Contradiction. ∎

## 5. Count

**5.1.** Σ_{z∈V} value(z) = Σ_{y∈B} (n(y) + [n(y) = 1]) ≥ 2|B| = 4r+2, where n(y) ≥ 1 is the number of neighbours of y in V.
**5.2.** By section 4 normal z contribute at most 3. With *excess* = value − 3, r+2 ≤ sum of the excesses of the high vertices in V. Each y has at most one solo partner, so in the table each vertex of B raises at most one entry.

| high vertices in V | largest sum of excesses | why |
|---|---|---|
| x_2, x_3, x_4 | 2+1+1 = 4 | 4.5(a,b), 4.4 |
| x_2, x_3 (x_4 ∈ B) | 2+1+1 = 4 | x_4 is solo-partnered with at most one of them |
| x_2, x_4 (x_3 ∈ B) | 4 | same |
| x_2 | 4 | 4.5(d) (or 2 by (a)) |
| x_3, x_4 (x_2 ∈ B) | 2 | 4.4 |
| x_3 or x_4 only | 2 | 4.4 |
| none | 0 | |

**5.3.** So r+2 ≤ 4, r ≤ 2, against r ≥ 3. ∎

(Machine checks: `search/arith_v2.py` runs the counting with the bounds of section 4: infeasible for all 27 placements, r = 3..8. `search/solo4.py` tests 3.1 and the moves of section 4 on all graphs on B with the stated degrees, r = 3, 4, 5: every vertex is good; the only configurations without a move have x_3, x_4 ∈ B∩N(x_2), |N(x_2)| = 4 and value 6.)
