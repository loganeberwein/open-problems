> **Unrefereed written proof. Not formalised in Lean.** See [README.md](README.md).

# Three deficient vertices, m = 5: every r

**Theorem.** A graph on 5r vertices that satisfies BKT(r,5) and has at most three deficient vertices (d_4 ≥ (r−1)m) has a K_r-factor, for every r ≥ 2.

r = 3 is a case of Li and Zhang, arXiv:2612.07708. Status: written proof, with two finite computations (section 6); not in Lean, not refereed.

By `T3-NOTES.md` (Reduction) it is enough to prove Rooted₃(r,5):

> H has 4r+1 vertices, Z ≠ ∅. For v ∉ Z: d(x_2) ≤ 6, d(x_3) ≤ 5, d(v) ≤ 3 otherwise; for v ∈ Z one more. H has a proper 4-colouring with class sizes r+1, r, r, r (a *state*). Then H−z has a proper 4-colouring with all classes of size r, for some z ∈ Z.

Take a counterexample with r least. r = 1 is trivial and r = 2 follows from BKT(2,5). Notation as in `M4-ALL-R-PROOF.md`: X_0 is the class of size r+1; "accessible", "solo", "partner" (z is the partner of y in P if z is the only neighbour of y in P). High = x_2 or x_3. *Finish* = an independent (r+1)-set whose class is accessible while the other classes have size r; this contradicts the choice of H. **Lemma K** (`T3-NOTES.md`): no transversal of the classes, disjoint from Z, has at most 3 edges leaving it.

Let a be the largest number of accessible classes of size r in a state. Theorem T (`T3-NOTES.md`, Cases 1–4) gives: if a = 1 then 3 ≤ r ≤ m−3 = 2, impossible. So a ∈ {2, 3}.

## 1. All classes of size r accessible (every m ≥ 5)

**Proposition 1.** Let p = m−1 ≥ 4 and t = 3. No state of a counterexample has all p−1 classes of size r accessible.

*Proof.* X_0 is disjoint from Z and each y ∈ X_0 has a neighbour in each of the p−1 classes. Normal y has d(y) ≤ p−1, so it has exactly one neighbour, its partner, in each.

(1) *Let z ∈ W be the partner of a normal y ∈ X_0. Then z ∉ Z, and z has a neighbour in every other class T of size r.*
 z ∈ Z: W−z+y and X_0−y give H−z. Now suppose z has no neighbour in T. Take a shortest path from T to a class meeting Z.
 If it avoids W: y → W, z → T, shift along the path: finish. So z has a neighbour in every T with a path avoiding W; in particular in the class after W on any shortest path through W.
 If it passes through W, let W' be the class before W on it and v ∈ W' a vertex without neighbour in W. If v ≁ y: y → W, z → T, shift; W receives y and v and loses z and its own exit, which is not z by the previous sentence. Finish. If v ~ y, then v is the partner of y in W'. The path from W to Z avoids W', so by the first part, applied to v and W', v has a neighbour in W. Contradiction.
(2) So a normal partner z of a normal y has at least p−2 neighbours in the other classes and exactly one, y, in X_0.
(3) Every W contains a vertex that is not a partner of a normal y: a vertex of Z, or the exit of W. Let h be the number of high vertices in X_0. If W is normal, its partners of the r+1−h normal vertices of X_0 are distinct by (2), so r+1−h ≤ r−1 and h = 2.
(4) If h ≤ 1, at most 2−h of the p−1 ≥ 3 classes contain a high vertex, so some W is normal and h = 2 by (3). So h = 2, every class of size r is normal, and each has exactly one vertex e_W that is not a partner of a normal vertex.
(5) x_2 ∈ X_0 has a neighbour in each W; by (2) it is e_W, and only e_W. Take W with W∩Z ≠ ∅. By (1), e_W ∈ Z. Then W−e_W+x_2 and X_0−x_2 give an equitable colouring of H−e_W. Contradiction. ∎

This closes a = 3 for m = 5, and replaces Lemma Q. From here on **a = 2, and r ≥ 3**.

## 2. Two accessible classes: set-up

A = the two accessible classes, B = the other 2r+1 vertices, in classes X_0, X_2. B∩Z = ∅ and each y ∈ B has a neighbour in both classes of A. H[B] is bipartite. e(y) = degree in B: at most 1 for normal y, 4 for x_2, 3 for x_3. A normal y with e(y) = 1 is solo in both classes; a normal y has at most one class in which it is not solo, and then e(y) = 0 and it has exactly two neighbours there.

- *Star*: both classes W, T meet Z. *Chain*: only U meets Z, W → U. An *exit* is a vertex of W without neighbour in U; there is one.
- W is *terminal* if the other class is accessible without it: both classes in a star, W in a chain.
- y ∈ B is *good* if B−y has a proper 2-colouring with sizes r, r.
- Among all states with a = 2 choose one with the most high vertices in A, and then one with x_2 ∈ A if possible.

**2.1.** Let z ∈ P be the partner of a good y. Then z ∉ Z. If P is terminal, z has a neighbour in the other class. In a chain, P = U: z has a neighbour in W, or y is adjacent to every exit. In the second case y is not solo in W, because an exit is not the partner of a good vertex.
*Proof.* As (1) above: y → P, then z → other class, shift, and colour B−y.

**2.2.** If z ∈ A is normal, |N(z)| ≤ 2 (N = neighbours in B), z partner of y_1 ≁ y_2 with y_1 good: contradiction. In the colouring of B−y_1, y_2 is the only possible neighbour of z; put z in its place; y_2 → P−z+y_1: finish.

**2.2a.** If B is normal, 2.2 holds without |N(z)| ≤ 2. *Proof.* Let |N(z)| = 3. Then z has no neighbour in the other class, so by 2.1 every y whose partner is z is non-solo in W, hence isolated in H[B]. The third neighbour of z is isolated too: a normal vertex with e = 1 is solo in both classes, so it would be such a y. So N(z)−y_1 is two isolated vertices, B−y_1 has an even number of them, and we may give the two different colours. Then y_2 is alone in its class: finish. ∎

**2.3 (Lemma S).** Let x ∈ A be high, x ∉ Z, with a neighbour in the other class of A, partner of y_1 ≁ y_2, y_1 good. Suppose that y_1 is solo in the other class or P is terminal. Then one of these holds:
 (i) |N(x)| = 5 and every isolated vertex of H[B] is in N(x);
 (ii) the high vertex of B is in N(x), and H[B] has at least three edges inside N(x);
 (iii) x_3 ∈ B, e(x_3) = 3, |N(x)| = 5, N(x) contains two pairs of adjacent normal vertices, and the only isolated vertex of H[B] is not in N(x);
 (iv) x_2 ∈ B, e(x_2) = 4, H[B] has two isolated vertices, both in N(x).
In particular there is no exception if B is normal and |N(x)| ≤ 4.
*Proof.* Colour B−y_1. If a class misses N(x): x goes there and y_2 has no neighbour in P−x+y_1, so there are three accessible classes, or X_0 is accessible. If a class has exactly one neighbour c of x, x takes its place; c goes to P−x+y_1 if it has no neighbour there (finish); if c is normal and has no neighbour in the other class of B it goes there, and y_2 again gives a third accessible class. When none of this is possible is a finite question: components of H[B] disjoint from N(x) matter only through the number of isolated ones; a pair of adjacent vertices is balanced; and two more isolated vertices outside N(x) never hurt. `lemmaS.py` runs over all types and finds exactly (i)–(iv). ∎

**2.4.** Let g ∈ B be high and good, with a normal partner z.
 In a terminal class this is impossible: z ∉ Z, z has a neighbour in the other class, |N(z)| ≤ 2, so z has a free class in B−g; exchanging gives a state with more high vertices in A.
 In U (chain): g is adjacent to every exit, otherwise the same exchange works, W keeps an exit, and there are more high vertices in A.
**2.5.** If x_2 ∈ B is good, x_3 is not its partner in a terminal class P. *Proof.* |N(x_3)−x_2| ≤ 3 and B−x_2 has only edges and isolated vertices, so some class has at most one neighbour c of x_3. None: exchange x_3 and x_2, against the choice of the state. One: x_3 replaces c; if c has no neighbour in P−x_3+x_2, finish; otherwise c has used three edges (x_3, one in P−x_3+x_2, one in the other class of A), goes to the other class of B, and again x_2 is in A instead of x_3. ∎
**2.6.** No two adjacent normal y, y' ∈ B have a common normal partner in both classes of A. Otherwise the two partners with y, y' are a transversal disjoint from Z with at most two leaving edges, against Lemma K.
**2.7 (bad vertices).** No high vertex in B: all good (H[B] has maximum degree 1). One high vertex g in B: g is good; a normal y is bad only if y is isolated in H[B] and e(g) = 3 with one isolated vertex, or e(g) = 4 with two. Both high in B, e(x_2) ≤ 3, e(x_3) ≤ 2: at most two bad normal vertices; x_2 is bad only if e(x_2) = 0 and e(x_3) = 3; x_3 is bad only if e(x_3) = 0 and e(x_2) = 3, or e(x_2) = 4 and e(x_3) = 0. (`bad2.py`; only components with a high vertex and isolated vertices matter.)

## 3. Every terminal class contains a high vertex

Let P be terminal and normal. value(z) = |N(z)| + #(vertices of B whose partner is z). Σ_{z∈P} value(z) ≥ 2|B| = 4r+2.

If z is the partner of a good vertex, value(z) ≤ 4 (2.1: |N(z)| ≤ 2). Otherwise z is a partner of bad vertices only, say of c of them, and value(z) ≤ 3+c, or 4+c if z ∈ Z. So the sum is at most 4r + β, β = number of bad vertices that are solo in P; it is at least 4r+2, so β ≥ 2.

- No high vertex in B: β = 0.
- One high vertex g in B: by 2.4 g has two neighbours in P, so e(x_2) ≤ 3 or e(x_3) ≤ 2, and β ≤ 1 by 2.7.
- Both in B. A good high vertex is not solo in P (2.4). If x_2 is solo in P it is bad, so e(x_3) = 3, x_3 is good and solo: contradiction. If x_3 is solo in P it is bad; e(x_2) = 4 would make x_2 good and solo; so e(x_2) = 3, no normal vertex is bad, β = 1. If neither is solo, e(x_2) ≤ 3, e(x_3) ≤ 2 and β ≤ 2. Equality forces e(x_2) = 3, so x_2 has exactly two neighbours in P and one in the other class T. In a star T is terminal, and if T is normal (it is, both high vertices are in B) x_2 is good and solo there: contradiction with 2.4. In a chain P = W is disjoint from Z and its exit is not a partner of a good vertex: value(exit) ≤ 3+c, and for the others with only bad partners 3+c as well; the sum is at most 4r−1+2 < 4r+2.

So in a star both classes contain a high vertex, and in a chain W contains one. **Both high vertices in B is impossible.**

## 4. What is left, as counting

Remaining: (S) star, x_2 and x_3 in different classes; (C) chain, W contains a high vertex and the other is in W, in U or in B. For r ≥ 4 all are excluded by counting vertices by type. The types of a pair of adjacent normal vertices, of a leaf of the high vertex in B, or of an isolated vertex of B are given by who its partner is in each class of A: a normal vertex of its own, a normal vertex shared with its neighbour, a high vertex, or none (not solo). The constraints are:

| Constraint in `types5.py` | Reason |
|---|---|
| \|B\| = 2r+1; each class of A has r vertices | definition |
| a normal partner of a good vertex has one partner-vertex, or a pair of adjacent ones, or (chain, U only) up to three that are all non-solo in W | 2.2, 2.1 |
| no pair shared on both sides | 2.6 |
| no isolated vertex non-solo on both sides; non-solo means two neighbours | section 2 |
| edges to non-solo vertices ("slots"): partner of one vertex 1; partner of a pair 0; other normal vertices 3; in Z, 4; one more for a partner in U without neighbour in W | d ≤ 3, 2.1 |
| a class that meets Z or has an exit has a vertex that is no partner of a good vertex | 2.1 |
| neighbours in B of a high vertex of A: at most 5 (x_2), 4 (x_3) if it has a neighbour in the other class; 6, 5 if not; one more in Z | degrees |
| vertices whose partner is a given high vertex: at most one, or an adjacent pair, or an exception of Lemma S | 2.3 |
| high vertex in B: not solo in W with a normal partner; x_2 never solo in W; if solo in U, adjacent to every exit | 2.4, 2.5 |
| groups of two or three with a common partner in U are adjacent to every exit; a normal exit has at most three neighbours in B | 2.1 |
| bad vertex only if e(g) = 3 and there is one isolated vertex | 2.7 (e(x_2) = 4 would make x_2 solo in W) |

**4.1.** These integer programs, with r as a variable, have no solution with r ≥ 4 (4 programs with one high vertex in B, 54 with none). CP-SAT: none with 4 ≤ r ≤ 10^6. z3, exact integer arithmetic and no upper bound on r: none (`types5_z3.py`, one second).

**Self-check of the table.** `search/table_check.py` lists all types of normal vertices from the definitions (degree bound, neighbours, solo or not, Z, star or chain), removes only what 2.1, 2.2, 2.2a, 2.4, 2.7 exclude, and compares the rest with the rows of `types5.py`: no type is missing (output in `search/table_check.out`). One point the table leaves implicit: an exit of W or a vertex of U cannot be the common partner of the bad vertex and of another isolated vertex, because the bad vertex is the only isolated vertex of H[B] (2.7).

**4.2 (why r is bounded; not needed with z3).** Every count that involves a high vertex is at most 6, so at most a constant c_0 < 200 in total. Let α, β, γ be the numbers of pairs of types (shared in W, split in U), (split, shared), (split, split); δ, ε, ζ the isolated vertices solo in both, only in W, only in U; k the normal vertices of A that are no partners. Up to c_0:
 r = α+2β+2γ+δ+ε+k_W, r = 2α+β+2γ+δ+ζ+k_U, 2r = 2(α+β+γ)+δ+ε+ζ.
Adding the first two and subtracting the third: α+β+2γ+δ+k ≤ 3c_0. The slots in W give 2ζ ≤ ε+O(c_0), those in U give 2ε ≤ 2ζ+O(c_0). Hence ε, ζ = O(c_0), and r = O(c_0), far below 10^6. ∎

So r = 3.

## 5. r = 3

For r = 3, a = 2 all 16 placements of x_2, x_3 were checked exhaustively (13 vertices). In fact all 42 placements with a = 1, 2, 3 were, so **Rooted₃(3,5) holds outright**, without sections 1–4 and without Theorem T. ∎

The earlier attempt at (3,5) timed out. The difference: the state is split by its number of accessible classes, which gives the solver "every y ∈ B has a neighbour in each accessible class" and "B∩Z = ∅" for free. Each case then takes at most 20 seconds.

The programs of section 4 do have solutions at r = 3 (for instance chain, x_2 ∈ W, x_3 ∈ B), so this computation is needed; it is not a formality.

## 6. What rests on computation
1. `cert35.py`: 42 CNFs with LRAT proofs. `validate35.py` re-derives every clause from the definition; `lratcheck.cpp` checks every proof. The Lean kernel accepts 41 of the 42 (standard axioms, `kernel35.log`), among them all 16 with a = 2; the rest had not finished. Only the 16 cases with a = 2 are needed, and these are in the package.
2. `types5.py` (4.1): two solvers agree, no certificate. This is the part a referee should attack first: not the solving, but whether the table in section 4 lists every type. For Lean, each program is linear integer arithmetic after splitting on its Boolean variables, so `omega` should close the branches.
3. `lemmaS.py`, `bad2.py`: finite lists in 2.3 and 2.7.

Independent test: `rnd5.cpp`, 150000 random near-extremal states for each r = 3..8, no counterexample (392 undecided, r = 7, 8).

## 7. Beyond m = 5
See `T3-ALL-M-PROOF.md`: m ≥ 6, every r, without computation.
