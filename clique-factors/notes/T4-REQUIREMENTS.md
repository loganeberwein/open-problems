# Four deficient vertices: what is proved, and exactly what is missing

Setting: graphs satisfying BKT(r,m) with d_5 ≥ (r−1)m. r = 3 is Li–Zhang (arXiv:2612.07708) for all m; m ≤ 4 is done for every r (`bkt_m_le_three`, `M4-ALL-R-PROOF.md`), m = 5 in `M5-ALL-R-PROOF.md` (v7). Everything below is a written proof, not in Lean, not refereed, and it uses `T3-ALL-M-PROOF.md`, which is itself being refereed. Notation as there. High vertices are now x_2, x_3, x_4 with

 d⁺(x_2) ≤ 2m−3, d⁺(x_3) ≤ 2m−4, d⁺(x_4) ≤ 2m−5, all others ≤ m−1.

**Rooted₄(r,m)** is Rooted₃(r,m) with this extra high vertex.

**Summary.** For m ≥ 6, Rooted₄ holds for all r if and only if no counterexample with r least has a state of one of the types Q1–Q5 of section 3. Parts A–E of section 2 dispose of all other states. m = 5 is separate (section 4).

## 1. The reduction, for every r and every number of deficient vertices

In the older notes Theorem R had the restriction r ≤ 4 (or t ≤ 3). It is not needed.

**Theorem R′.** Let r ≥ 2, 2 ≤ m, 1 ≤ t ≤ m. If BKT(r,m−1) holds for graphs with at most t deficient vertices and Rooted_t(r,m) holds, then BKT(r,m) holds for graphs with at most t deficient vertices.

*Proof.* F = complement, D(x_i) ≤ max(m, 2m−1−i) for i ≤ t, D ≤ m−1 otherwise. Take a counterexample with fewest edges; D(x_1) ≥ m by HS. Deleting an edge at x_1 and inserting its other end (Insertion lemma in `TWO-DEFICIENT-NOTES.md`, valid for every r) gives a state with root S ∋ x_1, |S| = r−1. J = {i ≥ 2 : x_i ∈ S}. Choose S with |J| least, then with the sum of J largest. If some vertex outside S has no neighbour in S, Rooted_t applies: the high vertices outside S satisfy its bounds after renumbering. So S dominates.
 There are n = (m−1)r+1 vertices outside S. If J = ∅ then ΣD(S) ≤ 2(m−1)+(r−2)(m−1) < n, contradiction. Let J ≠ ∅, k = |J|. For s ∈ S let c(s) be the number of y ∉ S whose only neighbour in S is s. Counting edges, ΣD(S) ≥ 2n−Σ_{s∈S}c(s), and c(s) ≤ D(s), so
 Σ_{i∈J} c(x_i) ≥ 2n − Σ_{i∈J}D(x_i) − 2Σ_{s∈S, s∉{x_i : i∈J}} D(s).
 The last sum is ≤ (r−k)(m−1), and D(x_i) ≤ 2(m−1)−min(i−1,m−2). Hence Σ_{i∈J}c(x_i) ≥ 2+Σ_{i∈J}min(i−1,m−2).
 Let i* = max J. At most i*−2 of the y counted here are high with an index below i*, while the right side is ≥ 2+min(i*−1,m−2) > i*−2. So some counted y, with only neighbour x_i, i ∈ J, is normal or is x_l with l > i* ≥ i. S' = S−x_i+y is independent and contains x_1. As S dominates and S ⊆ S'∪{x_i}, every remaining vertex loses a neighbour; since x_1 is removed too, the remaining graph satisfies the condition for m−1 (x_l has rank ≤ l−1 and D−1 ≤ max(m−1, 2(m−1)−1−(l−1))). Colour it and insert x_i. S' is a better root. Contradiction. ∎

So for any t the conjecture for at most t deficient vertices follows from Rooted_t(r,m) for all m > the last known case.

## 2. What carries over to t = 4

**A. Colour facts.** BKT for three deficient vertices (degrees ≤ 2b−2, 2b−3, 2b−4) is available for every b. Call it C₃.
Lemma K, Lemma K⁺, 1.1–1.6 hold unchanged, except that 1.4 and "good" need the high vertices that remain in B to be covered by C1, C2 or C₃.

**B. b = 1, m ≥ 6: only X_0 = {x_2,x_3,x_4}∪(normal) is left.** All m−2 classes of size r are accessible, every y ∈ X_0 is good. Let h be the number of high vertices in X_0. By step (1) of Proposition 1 in `T3-M5-PROOF.md`, the partner z of a normal y ∈ X_0 hits every other class; if z is normal, y is its only neighbour in X_0. In a normal class W the r+1−h normal vertices of X_0 have different partners, and the outlet vertex u_W is not one of them; so h ≥ 2. At most 3−h of the m−2 ≥ 4 classes contain a high vertex, so there is a normal class W. A high x ∈ X_0 has neighbours in W only among the h−1 vertices that are no partners. If h = 2 this is u_W alone, so x is solo at u_W, against 1.1. So h = 3. ∎

**C. The clean case with three high classes.** *2.1 of `T3-ALL-M-PROOF.md` holds with |M| ≤ 4, M = {U}∪𝓗', 𝓗' ⊆ 𝓗, |𝓗| ≤ 3.*
*Proof.* Let h' = |𝓗'|. Non-solo z: N(z) ≤ b+t+h'. b ≤ t and b ≥ t+h' are as before. Let s = t+h'−b, 1 ≤ s ≤ h'−1 ≤ 2. T = (D∖{i})∪𝓗', |T| = b+s−1. Non-solo z: N = 2b−γ, γ ≥ −s, at most s+γ edges to T∪{U}. Solo z: N = b−δ, at most |T'|+δ edges to any T' ⊆ T. Values give
 (*) Σ_y exc(y) + Σ_{solo}(b+δ−|S_z|) + Σ_{non-solo}γ = −2, so Σδ+Σγ ≤ −2.
 *Pair.* Some y has exactly two neighbours z_1, z_2 in i, both non-solo, with γ_1 < 0 and γ_2 ≤ b−2. Otherwise the edges at vertices with γ < 0, at least Σ_{γ<0}(2b+|γ|) of them, end at y with exc(y) ≥ 1 (≤ 3 per unit of exc), at y whose other neighbour is solo (≤ 1 per unit of b+δ−|S|), or has γ ≥ b−1 (≤ (b+1)/(b−1) ≤ 3 per unit of γ). The units available are Σ_{γ<0}|γ|−2 by (*). But 3|γ| ≤ 2b+|γ| for |γ| ≤ 2 ≤ b. Contradiction.
 *Exchange.* For X ∈ T, v ∈ X, v ≁ y, call X *usable* if one of z_1, z_2 misses X and the other can leave i for ρ by a path that avoids i and X. If X is usable, v has a neighbour in i∖{z_1,z_2}; otherwise i−z_1−z_2+v+y, X−v+z_j, shift: finish. The path may start with U; or with a class X' ∈ T, X' ≠ X, whose next step leaves T∪{i} (one exists: take the last class of T on a route to ρ avoiding i). Let l be the number of classes of T that are not usable.
 – Both miss U: only classes hit by both are lost; l ≤ s+γ_1 ≤ 1.
 – One misses U: only classes hit by the other are lost; l ≤ max(s+γ_1, s+γ_2)−1.
 – Both hit U: then s = 2, γ_1 = −1, z_1 misses all of T, and with X' as second exit l ≤ max(1, s+γ_2−1).
 In all cases l ≤ b−1 and l < s+3+γ_1+γ_2.
 *Count.* Let T' be the usable classes, |T'| = b+s−1−l ≥ s. y has at most |T'|+b−2 neighbours in ∪T'. So r|T'|−(|T'|+b−2) ≤ |T'|σ+Σδ+Σ(s+γ), the last sum over the r−σ−2 non-solo z ≠ z_1,z_2. By (*) the right side is ≤ |T'|σ+s(r−σ−2)−2−γ_1−γ_2 ≤ |T'|(r−2)−2−γ_1−γ_2. So |T'|−b+4+γ_1+γ_2 ≤ 0, i.e. s+3+γ_1+γ_2 ≤ l. Contradiction. ∎
 (Checked independently by integer programs, `search/gap.py`.)

**D. Three accessible high vertices and a normal accessible class: only blocked configurations are left.** Take α maximum among such states. Minimal cuts of A lie in 𝓗 (C). Put P = A. As long as the minimal cut D of P found lies in 𝓗, remove one of its classes from P; P stays connected and keeps all normal classes. At the end D contains a normal class. 𝓠 = A∖P ⊆ 𝓗, D' = D∖𝓗, t = |D'|, M = {U}∪𝓠∪(D∩𝓗), h' = |𝓠|+|D∩𝓗| ≤ 3. i ∈ D' is blocked if some class of 𝓠 does not reach ρ avoiding i; let 𝓠_i be the set of these classes. The sets 𝓠_i are disjoint: a class of 𝓠_i has a route through i, and a route that met another i' ∈ D first could continue inside P∖{i}. If some i ∈ D' is not blocked, C gives b ≤ t, and the clique count of 2.5 works: a y dropped at a blocked i is non-solo in a class of 𝓠_i, and these classes are different and outside D'. So all of D' is blocked, t ≤ |𝓠| and b ≥ t+1. The proofs of 2.6–2.8 cover h' ≤ 2 (a third high class, if any, lies in P outside D and plays no part; where 2.8 returns to 2.3(a), use the removal procedure just described). For h' = 3: non-solo values are ≤ b+t+3; a solo z ∈ i that misses μ classes of 𝓠_i, whose routes enter i through d different classes, has value ≤ 2b+μ−d (for b ≥ 3, by (2.c)). So the half count excludes b ≥ t+3, unless every blocked class has a *chain* (μ > d possible). What is left is type Q2.

**E. No accessible high vertex: only states with a high vertex in X_0 are left.** Suppose no state has an accessible high vertex. Section 8 of `T3-ALL-M-PROOF.md` applies: 𝒦 = the classes in B from which a class with a high vertex can be reached. In 8.3, |M| = 3 can occur, with D = 𝒩, M = 𝓗 and b° = t+1. There (non-solo z: at most 1+γ edges to T = (D∖{i})∪𝓗, |T| = b°+1) the pair and the count of C apply; every class of 𝓗 is an exit, so no class of T is lost for γ_1 = −1, γ_2 ≤ 0. In 8.4 |M| ≤ 4, which is C. All shifts that do not finish end in a state with the same α and a high vertex in X_0.
 Let ε_i be the number of classes of A∖{ρ} in which x_i has exactly one neighbour. Then
 e(x_2) ≤ 2b−2+ε_2, e(x_3) ≤ 2b−3+ε_3, e(x_4) ≤ 2b−4+ε_4,
 and if B−x_i is equitably colourable, ε_i = 0 (otherwise x_i could be made accessible). If all ε_i = 0, all y ∈ B are good by C1, C2, C₃, and the counts of 8.1 give a contradiction: the clique count now has |Y| = br−2, so b(r−1) ≥ br−2, b = 2 with equality; then every solo z has N(z) = |S_z| = 2, so x_2 has only the outlet vertex as possible neighbour in a class of D, against ε_2 = 0. From x_i ∈ X_0 (so ε_i = 0) and C2 one gets all ε = 0 except in the cases listed in Q5.

## 3. Exactly what is missing (m ≥ 6)

Rooted₄(r,m) holds for all r ≥ 2 iff no counterexample with r least has a state of one of these types. In each, α = |A| with the root, b = m−α.

**Q1.** b = 1, x_2, x_3, x_4 ∈ X_0. Then every class W of size r is normal and consists of r−2 partners of the normal vertices of X_0, the outlet vertex u_W and one more vertex e_W; no x_i is solo at u_W, so all three are adjacent to every e_W; x_4 has e_W as its only neighbour in at least two classes W, x_3 in at least one; in a terminal class all three are adjacent to both u_W and e_W.
 *Here the degree bounds must be used:* with unlimited degrees there are counterexamples ((r,m) = (3,4), (2,5), (3,5), (2,6); `search/three.out`).

**Q2.** x_2, x_3, x_4 accessible, a normal accessible class exists, and with P, 𝓠, D' as in D: h' = 3, all t classes of D' blocked, and either (t,b) ∈ {(1,2),(1,3),(2,3),(2,4),(3,4),(3,5)}, or b ≥ t+3 and every blocked class carries a chain (W → W' → i, W, W' ∈ 𝓠).
 *Correction (v7).* v6 cited exhaustive runs for (2,5), (3,4), (3,5), (2,6) as evidence that this type needs no degree bounds. That evidence was empty: the type needs ρ, three high classes and a normal class, so α ≥ 5, b ≥ 2, m ≥ 7.
 *Real evidence (v7, `search/q2c.py`), unlimited degrees for x_2, x_3, x_4 in three different accessible classes, at least one further accessible class:* no counterexample for (r,m) = (3,7) (all placements), (2,7), (2,8), (2,9) (all placements, every b ≥ 2). (4,7): two placements timed out at 15 minutes, the others were not run. For r ≥ 3 only the pair (t,b) = (1,2) has been tested.
 *Partial proof, degree-free.* **Lemma Q2a.** Let t = 1, D' = {u}, b = 2, W_1, W_2, W_3 the high classes, all direct at u, and suppose that u and B contain only normal vertices, and that the W_j contain v_j ∈ W_j missing u such that every v_j is non-adjacent to some v_k, k ≠ j. Then we finish.
 *Proof.* M = {U,W_1,W_2,W_3}. Let miss(z) ⊆ M be the classes missed by z ∈ u, h(z) = 4−|miss(z)|. Every y ∈ B has at most two neighbours in u (0.1); if it has two, it is solo in all other classes of A and isolated in H[B], so y ≁ v_j (2.4(c)). By 2.7 solo z have value ≤ 4. Non-solo z have N(z) ≤ 6−h(z). The half count is Σ_{z non-solo}(N(z)−4) = 2+Σ_{z solo}(4−value(z)).
 Let z be non-solo with N(z) ≥ 5, so h(z) ≤ 1, and let y ~ z have second neighbour z'. *Then z' misses no class of M.* First, if z' misses U: z misses some W_k; z' → U, z → W_k, v_k → u, y → u and shift: finish. So z' hits U. Let z' miss W_j. If z misses U: z' → W_j, v_j → u, y → u, z → U and shift: finish. If z hits U, then z misses all W_k; choose k with v_k ≁ v_j: z' → W_j, z → W_k, v_j, v_k, y → u, the outlet of u starts the shift: finish.
 So N(z') ≤ 2. A solo z' has value ≤ 3 and takes one such edge; a non-solo z' has N(z')−4 ≤ −2 and takes at most two. So each of the ≥ 5 edges at z costs at least 1 on the balance, while z gains at most 2: the sum of the gains minus the costs is ≤ 0 < 2. Contradiction. ∎
 *So the question is not settled:* no degree bound is known to be needed, none is proved to be unnecessary. Missing are (1,2) with a v_j adjacent to both others, the five pairs (1,3), (2,3), (2,4), (3,4), (3,5), and the chains.

**Q3.** x_2, x_3, x_4 accessible and no normal accessible class: (a) α = 4, one high vertex in each class, b = m−4 ≥ 2; (b) α = 3, two in one class and one in the other, b = m−3 ≥ 3; (c) α = 2, all three in one class, b = m−2 ≥ 4.
 *Here the degree bounds must be used* (counterexamples with unlimited degrees exist for all three patterns, for (r,m) = (3,5); `search/three.out`).

**Q4.** b ≥ 2 and exactly one or two of x_2, x_3, x_4 accessible.

**Q5.** b ≥ 2, no state has an accessible high vertex, α maximum, and
 x_2 ∈ X_0, ε_3 ≥ 1, ε_4 ≥ 2; or x_3 ∈ X_0, ε_2 ≥ 1, ε_4 ≥ 3; or x_4 ∈ X_0, ε_2 ≥ 1, ε_3 ≥ 2.
 *Here the degree bounds must be used:* for (r,m) = (2,6), α = 2 there is a counterexample with unlimited degrees and x_2, x_3, x_4 ∈ X_0.

As in the case t = 3, one may choose the state (for example by an order like (O1)–(O4)); an order that works for Q3 and Q4 together is part of what is missing.

### The two missing tools
Behind Q3–Q5 are two statements about colourings of B, not about accessibility.

**(T1) Bad vertices.** For t = 3 one high vertex in B had degree ≤ 2b−1, and C3 (`exceptional`) describes the graphs of that degree without an equitable colouring. For t = 4 the bounds allow
 – e(x_2) = 2b with everything else normal: x_3, x_4 accessible in different classes, each the only neighbour of x_2 there (Q4, two accessible; (2m−3)−1−1−1−2(α−3) = 2b);
 – two high vertices in B with degrees up to 2b−1 and 2b−2 (Q4, one accessible), which is one more than C2 allows.
 Needed: a description, like C3, of the graphs on bk vertices with no equitable b-colouring and degrees (≤ 2b; ≤ b−1, …) or (≤ 2b−1, ≤ 2b−2; ≤ b−1, …).

**(T2) Exact insertion of two high vertices.** Take the main subcase of Q3(c): V has one normal vertex u ∈ Z and no high vertex in Z. At least 4b+1 vertices of B have neighbours in V only among x_2, x_3, x_4, u, and N(x_2) ≤ 2b, so at least 2b+1 have them only among x_3, x_4, u; these contain independent y_1, y_2, y_3. Replacing x_3, x_4, u by them finishes, provided B−y_1−y_2−y_3+x_3+x_4 is equitably b-colourable. If two of the y_j are adjacent to x_3 and two to x_4, these have degree ≤ 2b−3 and ≤ 2b−4 there, inside the bounds of C2. The obstacle is only this: a y ∈ B with d⁺(y) = m−1, neighbours in V only among x_3, x_4, and not adjacent to y_1, y_2, y_3 gets degree b instead of b−1. If at most b−2 such vertices occur, the graph satisfies BKT(r,b). So **the full conjecture for smaller m (any number of deficient vertices up to b) would supply this step**; three or four deficient vertices are not enough as an induction hypothesis. This suggests inducting on m for all t at once, not on t.

## 4. m = 5
Settled in v7 for every r and every number of deficient vertices, by a written reduction and certified exhaustive runs: `M5-ALL-R-PROOF.md`. So by Theorem R′ the first open value is m = 6 with at least four deficient vertices: BKT(r,6) follows from Rooted₆(r,6). First results for Rooted₆ are in `M6-REDUCTION.md` (v8). The tool (T2) below asks for BKT(r,b) with any number of deficient vertices; it is now available for b ≤ 5.

## 5. Where the method itself stops
In C the count needs s ≤ 2. With h' = 4 high classes (five deficient vertices) s = 3 occurs, and for b = 2 (one class in D) the counts no longer force the pair in C (`gap.py`). With five high classes (s = 4) the double count fails too. So t = 4 is the last case in which this proof of the clean lemma works as it stands. This is a limit of the counting, not a counterexample.
