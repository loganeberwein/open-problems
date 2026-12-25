# BKT conjecture: two deficient vertices, m ≤ 3, and what happens at three

Complement form throughout. F is a graph on rm vertices, D is the degree in F, and *equitable* means a proper m-colouring with all classes of size r. "Normal" means D ≤ m−1, "high" means anything larger. HS is Hajnal–Szemerédi.

## Status

| Statement | Status | Where |
|---|---|---|
| **F.** D(u) ≤ 2m−2, D(w) ≤ 2m−3, all others normal ⇒ equitable (all r, m) | Lean | `twoHigh` |
| **F′.** BKT(r,m) and d₃ ≥ (r−1)m ⇒ K_r-factor (all r ≥ 2, m ≥ 1) | Lean | `bkt_two_deficient` |
| **G.** BKT(r,m) for m ≤ 3, every r ≥ 2 | Lean | `bkt_m_le_three` (`threeHigh`, `twoHigh_two`) |
| **E.** Fixed-root theorem with one unrestricted vertex w | Lean | `inside` |
| One-exchange obstruction, r = 4, m = 4, three deficient vertices | Lean | `CliqueFactors.Stuck` |
| **R.** Theorem R at m = 4: Rooted(r,4) ⇒ BKT(r,4) | Lean | `bkt_four_of_rooted` |
| **BKT(r,4)** for every r ≥ 2 (r = 3: also Li–Zhang, arXiv:2612.07708) | Lean | `Cert.bkt_four`; see [BKT-M4-NOTES.md](BKT-M4-NOTES.md) |

All Lean theorems use only `propext`, `Classical.choice`, `Quot.sound`.

## 1. Set-up

A *state* with root S (independent, |S| = r−1): a proper m-colouring in which S is a class, one other class has r+1 vertices and the rest have r. Arcs i→j: some vertex of class i has no neighbour in class j. A = classes with a path to S, a = |A|, q = m−a, B = vertices outside A, so |B| = qr+1 unless the big class is accessible (then F is equitable). Every y ∈ B has a neighbour in each class of A. z is *solo* for y if z is the only neighbour of y in the class of z. **The root S never changes**; that is what makes the potential work.

(†) If every vertex of B is normal, B−y is equitably q-colourable by HS.

(Solo) If z in class i is solo for y, B−y is q-colourable, and X reaches S without class i, then z has a neighbour in X. Otherwise move y to class i and z to X, and shift.

(Gain) If z in class i is solo for y₁ ≁ y₂, has at most q neighbours in B, and class i can be avoided by the other classes, exchange z with y₁ and put z into a free colour of B−y₁. The class of y₂ becomes accessible, so a increases.

**Two counts.** For a class V of A, summing over z ∈ V,

  2|B| ≤ Σ ( N_B(z) + #solo(z) ).  (half count)

For a set D of t accessible classes, each avoidable by all the others, y has at least t+1+e(y)−q solo partners in D (e = degree in B). If q ≤ t and all solo sets are cliques, then t|B| ≤ q·tr, a contradiction (clique count).

## 2. Theorem E: w in an accessible class, a ≥ 3

**Theorem E.** Every vertex outside S ∪ {w} is normal; D(w) is arbitrary. If some state with root S has w accessible and a ≥ 3, then F is equitable.

Take such a state with a maximum, and among those one whose w-class is nearest the root. Let W₀ be the class of w.

1. *Some class needs W₀.* Take a minimal cut set D among the classes cut off; W₀ ∉ D. Both counts apply (all of D is normal), so a increases.
2. *W₀ is avoidable.* Work in P = A∖{W₀} and take a minimal cut set D of P, t = |D|.
   - If W₀ has, for each i ∈ D, an arc to a class of P other than i, every i ∈ D is still avoidable in A. A non-solo z ∈ D has at most q+t+1 neighbours in B. The half count gives q ≤ t, and the clique count (y still has a neighbour in W₀) finishes.
   - Otherwise W₀ has a single outlet U₀ ∈ D. Let v₀ ∈ W₀ witness it. By (Solo), v₀ is solo for nobody, so each y ∈ N_B(v₀) has two neighbours in W₀. If z ∈ U₀ is solo for y ≁ v₀, then z has a neighbour in every other class (else z → W₀, y → U₀, v₀ → U₀, shift). Discard solo pairs (z,y) with z ∈ U₀, y ~ v₀: each such y loses at most one partner but gained one from its second neighbour in W₀. So the clique count still works when q ≤ t, which the half count gives when t ≥ 2 and is clear when q ≤ 1.
   - Left: D = {U₀}, q ≥ 2. *Normal witness v₀:* run the half count on U₀. Values are ≤ 2q except for at most one z₁ (its solo set lies in N_B(v₀), of size ≤ q+1), and the witness leaving U₀ has value ≤ q+2. This forces q = 2, N_B(z₁) = {y₁,y₂,y₃} all solo and isolated in B. Colour B−y₁+z₁ with classes of sizes r+1 ∋ y₂,y₃ and r ∋ z₁. The large class is accessible, so F is equitable. *Only w witnesses W₀ → U₀:* if every solo z ∈ U₀ has a neighbour in W₀, the half count on U₀ is a contradiction; otherwise exchange w with such a z. Then a is unchanged and w is one step nearer the root, a contradiction.

## 3. Theorem F

Let S contain u and not w, with a state. Since ΣD(S) ≤ (2m−2)+(r−2)(m−1) = r(m−1) < |V∖S|, always a ≥ 2. Take a maximum over all states with root S.

- **w accessible, a ≥ 3:** Theorem E.
- **w accessible, a = 2** (q = m−2). Let V be the class of w. If w is solo for y₁ ≁ y₂: colour B−y₁; w has at most 2q−1 neighbours there, so some class has at most one, c. Put w there. c goes into V−w+y₁ (then F is equitable) or into another free class. Now a ≥ 3, contradicting maximality. Otherwise the solo set of w is a clique of size ≤ q and the half count gives 2(qr+1) ≤ 3q + (q+1) + 2q(r−2) = 2qr+1, a contradiction. **The bound 2m−3 is exactly what is needed here.**
- **w ∈ B.** If w has exactly one neighbour in each of two non-root accessible classes, then one of them, W, is avoided by at least two classes. Put w into W in place of its neighbour z, and z into B or into a class z does not see. Then w is accessible with a ≥ 3: Theorem E. Otherwise N_B(w) ≤ 2q−1. The two counts apply (w is left out of the clique count; equality is excluded because w has a neighbour in a class of D) provided B−y is q-colourable for all but one y. That is the next lemma.

**Exceptional lemma** (`exceptional`). H on qr vertices, D(w) ≤ 2q−1, all others ≤ q−1, H not equitable. Then every x ≠ w not adjacent to w has degree q−1 and no common neighbour with w. (Every root S ∋ w dominates with equality; if x ∉ S has neighbour s ∈ S, exchange them.) So if B−y and B−y′ both failed, a vertex x ~ y′ in B−y would have degree ≥ q in B.

**Existence of S.** Induct on edges: delete ux with x ≠ w. If the class of u contains w and S dominates, some y sees only w in S (else ΣD(S−w) is too large). Colour the rest by HS, insert w as in the case a = 2, and use S−w+y.

For m = 2 the second vertex may have D = 2 = m; `twoHigh_two` treats this directly.

## 4. m = 3, every r

Degrees ≤ 4, 3, 3, then ≤ 2. For a state whose root does not dominate, a = 2, q = 1 and B is independent. No z in the second class V is solo for two vertices (else exchange z for both). If both middle vertices are in V, every y ∈ B is solo and |B| ≤ r, a contradiction. If not, the half count gives 2(r+1) ≤ 2r+1. Roots containing a middle vertex and dominating are changed as in section 3; the rest is coloured by Theorem 4.1 of the paper.

## 5. Three or more deficient vertices

This section records where the two-vertex argument stops. For m = 4 the gap is closed by a different argument, see [BKT-M4-NOTES.md](BKT-M4-NOTES.md).

**Where the argument stops.** Two high vertices outside the root can share a class. For a = 2, with V containing the high vertices x_i, i ∈ I, where D(x_i) ≤ 2m−1−i, and a normal witness to the root, the half count is contradictory exactly when

  Σ_{i∈I} (q+2−i) ≤ q,  q = m−2.

For I = {2} this is equality: no slack. For I = {2,3} it reads 2q−1 ≤ q, i.e. m ≤ 3. In general each class of D holding a high vertex costs one unit in "at least t+1+e(y)−q solo partners", and exactly one unit is available. So the argument handles t = 2 for every m and t = 3 only for m = 3.

A SAT search for states satisfying all local conclusions (r = 3, 4, 5; m = 3, 4, 5) agrees: none at t = 2 or m = 3, and one in every case with t = 3, m ≥ 4. Lean checks one with r = 4, m = 4 and degrees 6, 5, 4, 3, …: no single solo exchange makes a third class accessible. This is an obstruction to the potential "a", **not** a counterexample: the graph is equitable, and a chain of three sideways exchanges escapes. (An earlier version of my search wrongly reported that it never escapes.) So t = 3 needs a second potential for sideways moves, as "distance of w to the root" was in Theorem E.

**What seems to be true: Fixed-root statement.** Let D(x_i) ≤ max(m, 2m−1−i) for i ≤ m and all others normal. If a state has root S with S ∩ {x₁,…,x_m} = {x₁}, then F has an equitable colouring with a class containing S.
Exhaustive SAT search proves it for (r,m) with all m high vertices allowed: (3,4), (4,4); also (2,3), (3,3), (4,3), (2,4), (2,5). It fails as soon as a bound is raised by one.

**Theorem R.** Let r ≤ 4, m ≥ 2. Suppose BKT(r,m−1) holds and

 (FR⁺) if S ∋ x₁ is the root of a state and either S contains no other x_i or some vertex outside S has no neighbour in S, then F is equitable.

Then BKT(r,m) holds.

*Insertion.* Let T ∋ x₁ be independent, |T| = r−1, z ∉ T with a neighbour in T, and V∖(T∪{z}) equitably (m−1)-coloured. Then T is the root of a state or F is equitable. Proof: if z has no neighbour in T, T∪{z} is a class. If z is normal, it has ≤ m−2 neighbours outside T and a free class. If z = x_j with j < m, it has ≤ 2m−2−j neighbours over m−1 classes, so there is a free class or at least j classes with a unique neighbour. These j vertices are distinct and differ from x₁ and x_j, and at most j−2 of them are among x₂,…,x_{j−1}, so one is normal or x_l with l > j. Exchange it with z and repeat; the index increases, so this stops. If j = m, z has ≤ m−1 neighbours, so there is a free class or m−1 unique neighbours, and only m−2 other high vertices exist.

*Proof of R.* Take a counterexample with fewest edges and x₁ of largest degree (≥ m by HS). Deleting an edge at x₁ and using Insertion gives a state whose root S contains x₁. Let J = S ∩ {x₂,…,x_m}; so |J| ≤ r−2 ≤ 2. Choose S with |J| minimum, then with the sum of indices in J maximum. If J = ∅ or S does not dominate, use (FR⁺). Otherwise let i₀ = min J. At least (m−1)r+1−(i₀−2) vertices outside S are not among x₂,…,x_{i₀−1}. If all had a neighbour in S−x_{i₀}, then this number is at most ΣD(S−x_{i₀}), which is ≤ (r−1)(m−1) if |J| = 1 and ≤ (r−2)(m−1)+max(m, 2m−1−i₁) if J = {i₀ < i₁}; both are smaller. So some y, normal or x_l with l > i₀, sees only x_{i₀} in S. S′ = S−x_{i₀}+y is independent. Since S dominates, every vertex of V∖(S∪{y}) loses a neighbour, and as x₁ ∈ S the rest satisfies the complement condition for m−1. Colour it by BKT(r,m−1) and insert x_{i₀}. S′ is a better root, a contradiction. ∎

**BKT(4,4).** BKT(4,3) is Theorem G. (FR⁺) for (4,4) was checked by SAT: one run for each placement of x₂,x₃,x₄ in the root, the large class or the other classes (35 patterns, all UNSAT; CaDiCaL and Glucose agree). Each learned clause says "some edge lies inside a class of this equitable partition", which holds in every counterexample. Control: raising the bound of x₂ or x₃ by one produces counterexamples. This is computer-assisted and not yet formal; formalizing R and checking the UNSAT certificates would complete it.

(4,5) was tried on two of 150 patterns and timed out after about two minutes each.

## 6. Reproduce

    cd clique-factors/lean && lake build && lake env lean AxiomCheck.lean
    python3 search/fixed_root_sat.py 4 4 4 600 N     # root contains only x1
    python3 search/fixed_root_sat.py 4 4 4 600 S     # root contains other high vertices
