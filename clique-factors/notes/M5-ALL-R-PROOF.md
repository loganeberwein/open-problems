# BKT(r,5) for every r and every number of deficient vertices

Status: written proof with three computer parts (section 6). Not refereed, not in Lean. It rests on BKT(r,3), BKT(r,4) for all r (`bkt_m_le_three`, `M4-ALL-R-PROOF.md`), on Theorem R′ (`T4-REQUIREMENTS.md` §1) and on Lemma K. r = 3 is also Li–Zhang (arXiv:2612.07708).

**Theorem M5.** Let r ≥ 2 and let G be a graph on 5r vertices whose complement F has degrees D_1 ≥ D_2 ≥ … with D_i ≤ max(5, 9−i) for i ≤ 5 and D_i ≤ 4 for i > 5. Then G has a K_r-factor (F has an equitable 5-colouring).

By Theorem R′ with t = m = 5 it is enough to prove

**Rooted₅(r,5).** H is a graph on 4r+1 vertices, ∅ ≠ Z ⊆ V(H), d⁺(v) = d_H(v)+[v ∉ Z]. d⁺ ≤ 7, 6, 5, 5 for x_2, x_3, x_4, x_5 (*high* vertices) and d⁺ ≤ 4 for all others (*normal*). If H has a *state* (proper colouring with classes X_0 of size r+1 and three classes of size r) then H−z has an equitable 4-colouring for some z ∈ Z (*finish*).

So d_H ≤ 6,5,4,4 (high) and ≤ 3 (normal) outside Z, one more inside Z.

## 0. Set-up
A class of size r is *accessible* if it meets Z or has a vertex with no neighbour in an accessible class. A vertex v of an accessible class C is an *outlet* if v ∈ Z, or if v has no neighbour in some class that reaches Z by a path avoiding C. (Referee's definition; the literal "no neighbour in an accessible class" is wrong: complete 4-partite graph on {0,1,2},{3,4},{5,6},{7,8} minus 06,57,58,68, Z = {6}.) If X_0 is accessible, shifting finishes. Let H be a counterexample with r least, then |Z| least, then most edges. Among all its states take one with the number a of accessible classes largest, then with the set of high vertices in accessible classes heaviest (weights 8,4,2,1 for x_2,…,x_5). B = union of the other classes, b = 4−a, |B| = br+1, e(y) = degree of y in H[B]. a ≥ 1, since Z ⊄ X_0; a ≤ 3.
(0.1) Every y ∈ B has a neighbour in every accessible class.
y ∈ B is *good* if B−y has an equitable b-colouring. y is *solo* at z if z is its only neighbour in the class of z; S_z = {y ∈ B solo at z}, N(z) = number of neighbours of z in B.
(0.2) *A good y is not solo at an outlet vertex* (exchange them and shift: finish).
(0.3) *Lemma K.* Let K be disjoint from Z, with one vertex in each class. If at most 3 edges leave K, we finish. If exactly 4 leave, we finish unless the leaving counts are (4,0,0,0) or (1,1,1,1). [Colour H−K by minimality of r; a vertex with l leaving edges has ≥ 4−l free colours; finish if the sorted numbers are ≥ 1,2,3,4.]

## 1. a = 1 implies r ≤ 4
**(v9) Superseded: `UNIFORM-M.md`, Theorem U1, excludes a = 1 for every m ≥ 5 and every r.**
(v8: `M6-REDUCTION.md` §2 proves this for every m by one lemma, with the bound (m−1)(m−2)/2 − 2. It replaces 1.1–1.5. The text here is unchanged.)
b = 3, V the accessible class. BKT(r,3): a graph on 3r vertices with degrees ≤ 4,3,3 (three vertices) and ≤ 2 (others) has an equitable 3-colouring. Let n(y) ≥ 1 be the number of neighbours of y ∈ B in V. e(x_2) ≤ 6−n, e(x_3) ≤ 5−n, e(x_4), e(x_5) ≤ 4−n, normal e ≤ 2.

**1.1.** *Let y ∈ B be good and high, z ∈ V normal or lighter than y. Then y is not solo at z.*
Suppose it is. By (0.2) z ∉ Z. Put V' = V−z+y; V' still meets Z. Colour B−y with C_1,C_2,C_3 of size r. If z can be inserted, possibly after moving vertices between the C_i, we have a state with a heavier accessible set: contradiction. If a vertex c of B−y whose removal leaves B−y−c+z properly coloured in classes of size r misses V', then V'+c, minus a vertex of Z: finish. So every vertex c replaced below has a neighbour in V'.
 z has at most N(z)−1 neighbours in B−y: ≤ 2 (normal), ≤ 3 (x_4, x_5), ≤ 4 (x_3). A class without neighbours of z: insert z. Otherwise there is a class C_1 with exactly one neighbour c. c normal: c has neighbours z and in V', so ≤ 1 more; z replaces c, c goes to C_2 or C_3. For z normal some C_i is free. For z = x_4 or x_5 all three C_i have exactly one neighbour of z, and at most two high vertices are left in B−y, so a normal c exists. Let z = x_3, y = x_2, numbers (1,1,2), both single neighbours high: they are x_4 ∈ C_1, x_5 ∈ C_2, and C_3 is normal. x_4 replaces: z enters C_1; x_4 has ≤ 2 further neighbours in C_2 ∪ C_3; if one of these is free, done; otherwise it has one in each, and it replaces its neighbour c' ∈ C_3. c' is normal, has neighbours x_4 and in V', so ≤ 1 more, and one of C_1−x_4+z, C_2 is free for it. ∎

**1.2.** *All y ∈ B are good; n(x_2) ≥ 2; n(x_i) ≥ 2 unless x_i is solo at a heavier high vertex.*
 x_2 ∈ B: B−x_2 has degrees ≤ 4,3,3,2,…, so x_2 is good, and by 1.1 and (0.2) n(x_2) ≥ 2, e(x_2) ≤ 4. x_3 ∈ B: B−x_3 has degrees ≤ 4,3,3,2,…: good; if x_2 ∈ B then n(x_3) ≥ 2 and e(x_3) ≤ 3. x_4 ∈ B: the others in B have e ≤ 4,3,3 (if x_2 ∈ V then x_3 ≤ 4, x_5 ≤ 3): good. The same for x_5. Normal y: if x_2,…,x_5 ∈ B then n ≥ 2 for all, e ≤ 4,3,2,2; otherwise at most three high vertices, with e ≤ 4,3,3. ∎

**1.3.** *z ∈ V∩Z: S_z = ∅. z ∈ V normal, z ∉ Z: S_z is a clique of normal vertices, |S_z| ≤ 2.*
 By (0.2), 1.1. If y_1 ≁ y_2 in S_z: V' = V−z+y_1; z has ≤ 2 neighbours in B−y_1, a free class; y_2 misses V'; so its class is accessible: a ≥ 2 or finish. |S_z| = 3 would make {z}∪S_z a component K_4: Lemma K.

**1.4.** *Let X_B be the set of high vertices in B, |X_B| ≤ 2, z ∈ V high, z ∉ Z. Then S_z is a clique, so |S_z| ≤ 3; |S_z| = 3 only for z = x_2, and only if x_3 ∈ X_B or X_B = {x_4,x_5}.*
 Let y_1 ≁ y_2 in S_z, V' = V−z+y_1, C_1,C_2,C_3 an equitable colouring of B−y_1. If z can be inserted with moves inside B, then y_2 or whatever happens to it gives a ≥ 2 or a finish as in 1.3 (y_2 misses V'; a replaced vertex that misses V' finishes). So replaced vertices have a neighbour in V'. As in 1.1 a class with no neighbour of z, or with exactly one, which is normal, is enough. Call a class *normal* if it has no high vertex.
 z = x_4, x_5: ≤ 3 neighbours, one in each class, ≤ 2 of them high. Done.
 z = x_3: ≤ 4 neighbours, worst case (1,1,2) with single neighbours c ∈ C_1, c' ∈ C_2 both high, X_B = {c,c'}, C_3 normal. One of them, say c, is x_4 or x_5; it has ≤ 2 further neighbours in C_2 ∪ C_3; free class, or one in each, and then it replaces a normal c'' ∈ C_3, which has ≤ 1 further neighbour and one of C_1−c+z, C_2 free.
 z = x_2: ≤ 5 neighbours. (1,1,≤3), both single neighbours high: the same argument. (1,2,2), single neighbour c ∈ C_1 high. Let c' be the other high vertex of B, if any. If c' ∈ C_1 or c' does not exist, C_2, C_3 are normal, c has ≤ 3 further neighbours, so ≤ 1 in one of them; replace as before. Let c' ∈ C_2. If c has ≤ 1 neighbour in C_3, use C_3. Otherwise c has ≥ 2 in C_3, so c = x_3 with exactly 2 there and ≤ 1 in C_2, or C_2 is free. If the neighbour in C_2 is normal, replace it. If it is c' ∈ {x_4,x_5}: c enters C_2−c'; c' has neighbours c and in V', so ≤ 2 in (C_1−c+z) ∪ C_3; a free class, or one in each, and c' replaces a normal c'' ∈ C_3, for which C_1−c+z or C_2−c'+c is free.
 So S_z is a clique; H[B] is 3-coloured, so |S_z| ≤ 3. If |S_z| = 3, K = {z}∪S_z is a K_4 disjoint from Z; its leaving edges are ≤ 3, 2, 1, 1 for x_2, x_3, x_4, x_5 ∈ K and 0 for normal vertices. x_2 is solo at no vertex (1.2). By Lemma K the sum is ≥ 5: K contains {x_2,x_3} or {x_2,x_4,x_5}; x_2 = z. (Sum exactly 4 occurs for {x_2,x_4}, {x_2,x_5}, {x_3,x_4,x_5}; no vertex has all 4, a normal vertex has none.) ∎

**1.5 Count.** Each y ∈ B with one neighbour in V contributes 2 to Σ_{z∈V}(N(z)+|S_z|), every other y at least 2. So 6r+2 ≤ Σ_{z∈V} val(z), val(z) = N(z)+|S_z|, i.e. r+2 ≤ Σ_{z∈V}(val(z)−5). Normal z: val−5 ≤ 0, and ≤ −1 if z ∈ Z. High z ∉ Z, |X_B| ≤ 2: ≤ 3 (4 in the exceptional case), 2, 1, 1 for x_2,…,x_5; high z ∈ Z: val = N(z), at least one less. V∩Z ≠ ∅, so the sum is at most (sum of these maxima) − 1:

| X_B | bound for r+2 |
|---|---|
| ∅ | 3+2+1+1−1 = 6 |
| {x_3} | 4+1+1−1 = 5 |
| {x_4} or {x_5} | 3+2+1−1 = 5 |
| {x_2} | 2+1+1−1 = 3 |
| {x_4,x_5} | 4+2−1 = 5 |
| {x_3,x_4}, {x_3,x_5} | 4+1−1 = 4 |
| {x_2,x_i} | ≤ 2+1−1 = 2 |
| three | val ≤ 2N(z): x_2: 7−1 = 6; x_3: 5−1 = 4; x_4, x_5: 3−1 = 2 |
| four | −1 |

So r ≤ 4. ∎

## 2. a = 3 implies r ≤ 7
b = 1, B = X_0 is independent, every y ∈ B is good. A normal y ∈ X_0 has exactly one neighbour (*partner*) in each of V_1, V_2, V_3.

**2.1.** *Let z ∈ V_i be a partner of a normal y ∈ X_0. Then z ∉ Z, z is no outlet vertex, z hits both other classes V_j. If z is normal then N_B(z) = {y} and z has exactly one neighbour in each V_j.*
 If z misses V_j: y → V_i, z → V_j, then shift along a shortest path from V_j to Z. If the path uses V_i, the vertex w that enters V_i is an outlet vertex, so y is not solo at w, so w ≁ y as y is solo everywhere. Finish.

**2.2.** *Let y be normal, z ∈ V_i a normal partner, u ∈ V_j the neighbour of z. Then u is high, or u is a partner of y, or u is normal with N_B(u) = ∅, exactly two neighbours in V_i and exactly one in the third class, which is not a normal partner of a normal vertex of X_0.*
 Exchange y and z: V_i' = V_i−z+y, X_0' = X_0−y+z (independent by 2.1). Outlet vertices are not adjacent to y, so all three classes stay accessible. z is now a normal vertex of X_0' with partner u. If u is normal, 2.1 gives N_{B'}(u) = {z} and exactly one neighbour of u in V_i' and in V_k. If u ≁ y then N_B(u) = ∅ and u has two neighbours in V_i. If the neighbour of u in V_k were a normal partner of a normal vertex, the same argument with V_k in place of V_i would give two neighbours in V_k. ∎
 Call the last kind of u *of type (j,i)*.

**2.3.** *Let y be normal with partners z_1,z_2,z_3. (a) If all are normal they are pairwise non-adjacent. (b) If exactly one is high and it is x_4 or x_5, the two normal ones are non-adjacent.*
 Lemma K for K = {y,z_1,z_2,z_3}: y has 4 free colours. (a) two adjacent: free colours ≥ 3,3,2,4. (b) ≥ 1,3,3,4.

**2.4.** *If a high x ∈ V_i is solo for exactly two normal y_1,y_2 ∈ X_0, then N(x) ≥ 3.* Otherwise X_0−y_1−y_2+x is independent, and V_i−x+y_1+y_2 minus the outlet vertex (≠ x) and a shift finish.

**2.5 Count.** Let Y be the set of normal vertices of X_0, h_B = |X_0∖Y|, s_x = |S_x∩Y| for high x in V_1∪V_2∪V_3, H_i the high vertices in V_i, P_i the normal partners in V_i of vertices of Y, U_{ij} the vertices of type (i,j), T_i the other normal vertices of V_i.
 |Y|+h_B = r+1, |P_i|+Σ_{x∈H_i}s_x = |Y|, |P_i|+|T_i|+Σ_j|U_{ij}|+|H_i| = r.
 – T_i ≠ ∅ or some x ∈ H_i has s_x = 0 (outlet vertex).
 – Each high h ∈ X_0 has in V_i a neighbour in T_i∪H_i (2.1, 2.2).
 – High x ∈ V_i with e_{xj} neighbours in V_j: N(x)+Σ_je_{xj} ≤ 6,5,4,4, and e_{xj} ≥ 1, if s_x > 0; ≤ 7,6,5,5 if s_x = 0; 2.4.
 – By 2.2, for i ≠ j: |P_i|−(number of y whose partners in V_i, V_j are normal and adjacent) ≤ 2|U_{ji}|+Σ_{x∈H_j}e_{xi}; adjacent only as 2.3 allows.
 These linear conditions bound r. `b1cnt.py` maximizes r over all 51 distributions of x_2,…,x_5 over V_1,V_2,V_3,X_0 (up to permutation of the V_i). **Result: r ≤ 7; and r ≥ 6 only for x_4,x_5 ∈ X_0 with x_2,x_3 ∉ X_0 (r ≤ 7), or x_3,x_4,x_5 ∈ X_0, x_2 ∉ X_0 (r = 6).**

## 3. a = 2 implies r ≤ 8
**(v9) a = 2 implies r ≤ 4.** Two programs. (A) `ta10.py` = `ta9.py` with the referee's lines (i)–(vii) and the repaired (R6), 5 ≤ r ≤ 1000: 43,939 of 43,940 structures impossible. **(v10)** `ta11.py` = `ta10.py` with one more line excludes all 43,940. The missing line: the outlets among the vertices that host bad solos host no good solo (0.2), so the vertices with good solos (≤ 3 each) are other vertices. Without it one vertex could serve as outlet and as host of the good x_4. *Count of structures:* the referee's 46,330 = 19,516 (star, up to V ↔ W) + 26,814 (chain), with x_4, x_5 kept distinct; 43,940 = 2·21,970 takes x_4, x_5 up to symmetry and counts V ↔ W twice in the star. Both are the same set, s = 0,…,14 (`cnt2.py`). (B) `a2full.py`, which gives every vertex of V and W its full neighbourhood type and applies (R1)–(R8) to each type, excludes it, and all 137 structures of the old list, for 5 ≤ r ≤ 1000. (B) was tested on 780 states of genuine counterexamples for raised bounds: none rejected.
*Large r.* val(z) = N(z)+|S_z|; Σ val ≥ 4r+2 over a class whose vertices are hit by all of B. For normal z, val ≤ 4, except for ≤ 27 vertices with bad solos (excess ≤ 4 each); high vertices have total excess ≤ 30. val = 4 only if S_z = N(z) is an edge (P), or z ∈ Z has 4 neighbours, none solo (Q). So at most 128 normal vertices of a terminal class have val ≤ 3, and at most 4 have an S_z with a high vertex. *Chain:* W has no Q, so W contains ≥ r−136 vertices of type P. By (R6) and (R5) the ends of these edges, except ≤ 19 at high vertices, have pairwise different normal neighbours in V: 2(r−136)−19 ≤ r, r ≤ 361. *Star:* a neighbour of a Q-vertex of V is solo in W at pairwise different normal vertices with val ≤ 3, except boundedly many (≤ 19 at high vertices, ≤ 27 bad); so V has ≤ 95 vertices of type Q, hence ≥ r−231 of type P, and W likewise. By (R6) each K_2 is used once: 2(r−231) ≤ r, r ≤ 534. ∎

*Correction (2026-12-31, from the referee).* The excess bound was 22 and the final bounds were r ≤ 291 (chain) and r ≤ 462 (star). The counts inside the paragraph above (128, 136, 95, 231) are those of the old bound and have not been recomputed here; the final bounds 361 and 534 are the referee's figures, not rederived. Both are below the 1000 that the programs cover. The corrected line of `ta11.py` (item (vi): `3*(one1-NE-bo)+mg >= sum(gm[c])`, since a normal vertex of V can host a good high x together with x's own leaf) was run by the referee as `ta11v.py`: all 43,940 structures impossible (`referee/m5-final-v5/logs/ta11v.log`).
The text below is the v7 version.
b = 2. Two cases: *star*: both accessible classes V, W meet Z; *chain*: only V meets Z, and W has an outlet vertex w_0 without neighbour in V. Rules (proofs in brackets; all are exchanges as above).

(R1) Normal y ∈ B has e(y) ≤ 1, and Σ over V, W of its numbers of neighbours is ≤ 3−e(y). So H[B] consists of isolated normal vertices (K_1, s of them), edges between normal vertices (K_2), and components with high vertices; the normal neighbours of a high vertex in B are leaves, solo in V and in W; so are both ends of a K_2. H[B] is given by the edges between high vertices, the numbers of leaves and s. It is bipartite, and an equitable (near-equitable) 2-colouring exists iff 0 (iff 1) is a signed sum of the imbalances of the components; so "good" is computed exactly.
(R2) A good y is not solo at an outlet vertex. If a good y is solo at z ∈ V (star), z hits W, and symmetrically; in a chain z ∈ W hits V, and z ∈ V hits W if y is solo in W. [Otherwise y → class of z, z → other class, whose outlet vertex, not adjacent to y, moves on.]
(R3) A good high h ∈ B is not solo at a normal vertex, except at one in V, in a chain, when h is not solo in W. [z ∉ Z; z has ≤ 2 neighbours in B by (R2), so ≤ 1 in B−h, a free class; the new state is heavier, W stays accessible.]
(R4) (exact exchange; the clause on the only outlet is needed: complete 4-partite graph on the same classes minus 25,36,46, Z = {5,7,8}) If y_1 ≁ y_2 are solo at z, z is not the only outlet vertex of its class, then B−y_1−y_2+z has no equitable 2-colouring. [z leaves, y_1,y_2 enter, another outlet vertex leaves.] For high z this is a finite table of neighbourhood types in H[B].
(R5) (gain) If y_1 ≁ y_2 are solo at a normal z and y_1 is good, then we have a chain, z ∈ V, and y_1 has at least two neighbours in W. [Otherwise z hits the other class by (R2), so N(z) ≤ 2 and z has a free class in B−y_1. In V−z+y_1 (or W−z+y_1) the other accessible class stays accessible: in a chain with z ∈ V because w_0 is not adjacent to y_1, which is solo in W. y_2 misses the new class: a = 3 or finish.] So a normal vertex that is solo for several pairwise non-adjacent vertices exists only for bad ones, or in V, in a chain, together with good ones that have ≥ 2 neighbours in W; the latter only if (R4) does not finish.
(R6) Let the ends y,y' of a K_2 have the same neighbour v ∈ V and the same neighbour w ∈ W. Then one of the leaving counts of v, w (1 for a normal vertex, at most 4,3,2,2 for x_2,…,x_5) is ≥ 4, or both are ≥ 3. [y and y' are good, so v, w ∉ Z and each hits the other class. Lemma K for {y,y',v,w}: y, y' have no leaving edge; (3,2) leaves lists 1,2,4,4; (4,0) is excluded because v, w are adjacent to a vertex of the other class.]
(R7) Degrees. A normal vertex of V or W has ≤ 3 neighbours, 4 if in Z; a non-outlet vertex of W (chain) has a neighbour in V. So in a chain: number of edges V–W ≥ r − (outlet vertices of W), and these edges and those to B share the degrees of V.
(R8) V and W have outlet vertices; by (R2) these are solo for bad vertices only.

`ta9.py` (run through `ta8.py`) maximizes r subject to linear forms of (R1)–(R8), for every distribution of x_2,…,x_5 over V, W, B, star or chain, and every structure of H[B] (s = 0,…,12 exactly, and s ≥ 13, where all vertices are good). **Result: r ≤ 5 in all star cases, r ≤ 8 in all chain cases. Exactly 137 pairs (distribution, structure of H[B]) allow r ≥ 5; 58 of them r ≥ 6, 19 r ≥ 7, one r = 8 (list: `search/l9.txt`).**

## 4. Conclusion of the reduction
A least counterexample to Rooted₅(r,5) has r ≤ 8. With a = 1: r ≤ 4. With a = 3: r ≤ 7, r = 6, 7 only in the listed placements. With a = 2: r ≤ 8, r ≥ 5 only in the 137 listed cases. All of these, and all cases with r ≤ 4, are excluded by the runs of section 6. So Rooted₅(r,5) holds for all r ≥ 2, and with BKT(r,4) and Theorem R′ so does BKT(r,5). ∎

## 5. Normalizations used in the exhaustive runs
N0. |Z| least: |Z| = 1 or every v ∈ Z has degree (bound)+1. [Otherwise Z−v is still legal.]
N1. Most edges: of two non-adjacent vertices in different classes one has full degree. [Adding the edge keeps degrees, the state, Z, and the failure.]
N2. The state is best (a, then weight): a partition with a certified set of accessible classes that is better is excluded.
N3. Normal vertices of a class are interchangeable: sorted by (in Z, adjacency to x_2,…,x_5).
Every other clause says: z ∉ Z, or this equitable partition of H−z has an edge inside a class.
When H[B] is prescribed (a = 2, r ≥ 5) one 2-colouring of it is enough: recolouring B changes neither V, W nor their accessibility.

## 6. The exhaustive runs
| r | a | cases | how the cases are given | result |
|---|---|---|---|---|
| 2 | 1,2,3 | 408 placements | all distributions of x_2,…,x_5 over the classes (up to symmetry) | 328 UNSAT, 80 do not fit |
| 3 | 1,2,3 | 408 placements | same | 400 UNSAT, 8 do not fit |
| **4** | 1,2,3 | **408 placements** | same; no use of sections 1–3 | **408 UNSAT** |
| 5 | 3 | 160 placements | all | 160 UNSAT |
| 6, 7 | 3 | 12 + 9 placements | section 2 | 21 UNSAT |
| 5, 6, 7, 8 | 2 | 137 + 58 + 19 + 1 | section 3, H[B] prescribed | 215 UNSAT |

(v8) A much smaller set of certificates, 28.3 million hints for all of m = 5, is described in `CERTIFICATES-V8.md`; it uses sections 1–3 also for r ≤ 4.

Every UNSAT answer has an LRAT proof that was checked (28 GB in total, not shipped; the files `cert_*.jsonl` give for each case the SHA-256 of the CNF, the number of clauses and proof steps; `python3 certall.py r234 r5a3 r67a3 a2struct` repeats everything in about 1.5 hours on two cores).

**So BKT(4,5) holds, for every number of deficient vertices, by the row r = 4 and Theorem R′ alone.**

Cross-check of section 3: 27 of the 160 placements (v7 said 72; the number of placements with a = 2 is 160) with r = 5, a = 2 were also run without prescribing H[B]; all UNSAT.

Proofs: each case is a CNF; CaDiCaL writes an LRAT proof, `lratchk2.cpp` (independent, 40 lines) checks it. `validcl.py` checks the partition clauses from the definition (samples: 53 cases with r ≤ 4, 60 with r = 5, a = 3, 30 with a = 2, 4 with r = 6, 7; about 17 million clauses, all legal).

## 6a. What is left of the finite part (v9)
a = 1: nothing (Theorem U1). a = 2: r = 2, and 30 + 5 structures with r = 3, 4 (`r34full.py`). a = 3: 14 of the 83 patterns of v8, all with at least 3 high vertices in X_0 (Theorem U2). The v8 certificates of these cases have together about 0.53 million hints. They are certificates for the CNFs only: they do not certify N1–N3 or the reduction. The 408 v7 proofs of (4,5) stay as a separate route that needs only Theorem R′ and N0–N3.

## 7. What a referee should attack first
1. The modelling step from (R1)–(R8) to `ta9.py`, which is code, not text. Test: states of genuine counterexamples for raised degree bounds must satisfy the program : for a = 2 the final program was tested on 1,996 runs that ended in such a state (`sound9.py`; the r = 3 runs were done twice), for a = 3 on 1,021 (`sound3.py`); none rejected. While writing (R5) and (R8) down I found two constraints that were too strong and one that had no proof; these are repaired, and all numbers here are from the repaired version (`ta9.py`; star cases `ta8.py`, which is the same there). The random test had not found them.
2. The base clauses of the encoding (degrees, accessibility, N0–N3) are produced by one program. Tests: raised bounds give counterexamples, and these are verified from the definition (`ctlB.py`: 62 of 62).
3. 1.1 and 1.4 (chains of replacements).
