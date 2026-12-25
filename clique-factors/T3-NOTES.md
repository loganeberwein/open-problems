# Three deficient vertices (t = 3), m ≥ 5

Li and Zhang (arXiv:2612.07708) settle r = 3 for all m, and m = 4 is `M4-ALL-R-PROOF.md`. Written proofs below; not in Lean except where a Lean name is given.

## Result

p = m−1, q = m−2. **Rooted₃(r,m)**: H on pr+1 vertices, Z ≠ ∅, a proper p-colouring with class sizes r+1, r, …, r; for v ∉ Z: d(x_2) ≤ 2q, d(x_3) ≤ 2q−1, d(v) ≤ q otherwise; one more is allowed for v ∈ Z. Conclusion: H−z is equitably p-colourable for some z ∈ Z.

Rooted₃(r,m) ⇒ BKT(r,m) for graphs with three deficient vertices: the proof of Theorem R works for every r, because J ⊆ {x_2, x_3}, with `bkt_two_deficient` as the statement for m−1.

Let a(c) ≥ 1 be the number of accessible classes of size r in a state c.

**Theorem T.** Let (H, Z) be a counterexample to Rooted₃(r,m), m ≥ 5, with r least. Then r ≥ 3, and one of these holds:
 (I) some state has a(c) ≥ 2;
 (II) every state has a(c) = 1, 3 ≤ r ≤ m−3, and in every state x_2 and x_3 both lie in the accessible class.
For **m = 5 only (I) is left.**

In terms of the three cases left last time: "a high vertex outside the accessible classes" is closed when a = 1; "both in the accessible class" shrinks from r ≤ m−1 to r ≤ m−3; "two or more accessible classes" is open, with one lemma below.

r ≥ 3: r = 1 is trivial; r = 2 follows from BKT(2,m) (Chvátal) by joining a new vertex to V(H)∖Z.

## Removal lemma

**Lemma K.** Let K ⊆ V(H)∖Z have exactly one vertex in each class of some state and at most p−1 edges leaving it. Then H is not a counterexample with r least.
*Proof.* H−K satisfies the hypotheses for r−1. Take z ∈ Z with H−K−z equitable. A pair (k, colour) is blocked only by an edge leaving K, so at most p−1 pairs are blocked. If i vertices of K had at most i−1 free colours between them, at least i(p−i+1) ≥ p pairs would be blocked. By Hall's theorem K can be put back with distinct free colours. ∎

This is the second potential: not the position in a chain of sideways exchanges, but r.

## Proof of Theorem T

Assume a(c) = 1 for all states. V is the accessible class, B the other q classes, |B| = qr+1, B∩Z = ∅, every y ∈ B has a neighbour in V. Degrees in B: e(y) ≤ q−1 for normal y, e(x_2) ≤ 2q−1, e(x_3) ≤ 2q−2. y is *good* if B−y has an equitable q-colouring. Solo and value as in the m = 4 proof; Σ_{z∈V} value(z) ≥ 2qr+2. A new state whose accessible class misses the neighbourhood of a vertex outside it would have a ≥ 2; call this *gain*.

**V1.** z ∈ Z is solo for no good y.
**V2.** z normal, ∉ Z: |N(z)| ≤ q. If z is solo for y_1 ≁ y_2 with y_1 good, z finds a free class in B−y_1: gain. If z is solo for a clique Q of q normal vertices, then Q∪z is a component K_p disjoint from Z: Lemma K. So value ≤ 2q−1, or value = 2q and z is solo for a high vertex or for two bad vertices.
**V3.** x_2 ∈ V∖Z, x_2 solo for y_1 ≁ y_2, y_1 good: contradiction.
*Proof.* At most 2q−1 neighbours are left in q classes, so a class C has at most one. None: gain. One, c: put x_2 there instead of c; V' = V−x_2+y_1. c without neighbour in V': V'+c is the big class, done. c normal with a neighbour in V': at most q−2 more neighbours, q−1 other classes, so it moves: gain with y_2. c = x_3 with a neighbour in V': at most 2q−3 more neighbours in q−1 other classes, so some class E has at most one of them. None: move, gain. One, c_1 (normal): c goes to E instead of c_1. If c_1 has no neighbour in V', done. Otherwise c_1 has used c and a neighbour in V', and has at most q−2 more for the q−1 classes other than E: it moves, gain. ∎
**V4.** The same for x_3 ∈ V∖Z: at most 2q−2 neighbours are left, so either a class has none, or two classes have exactly one; one of these two is normal.
**V5.** If x_2 ∈ V∖Z is solo for a clique Q of q normal vertices, then Q∪x_2 is a K_p with at most 2q−q = q = p−1 leaving edges: Lemma K. Same for x_3. So value(x_2) ≤ 3q−1 and value(x_3) ≤ 3q−2, or one more if the clique contains the other high vertex, which is then in B.
For x_2 ∈ Z (x_3 ∈ Z) the value is at most 2q+1 (2q) plus the number of bad vertices it is solo for.

**Case 1: x_2 ∈ V, x_3 ∈ B.** B−y is q-colourable for every y (`oneHigh`: e(x_3) ≤ 2q−2; Hajnal–Szemerédi for y = x_3). So all are good, and x_3 raises one entry by 1. If x_2 ∉ Z: 2qr+2 ≤ (3q−1)+(q+1)+(r−2)(2q−1)+1 = 2qr−r+3. If x_2 ∈ Z: 2qr+2 ≤ (2q+1)+(r−1)(2q−1)+1 = 2qr−r+3 (other vertices of Z have value ≤ q+1 ≤ 2q−1). Both give r ≤ 1.

**Case 2: x_3 ∈ V, x_2 ∈ B.** x_2 is good. At most one normal y is bad: if y is bad then y ≁ x_2 (else e(x_2) drops to 2q−2 and `oneHigh` applies), and `exceptional` says that in B−y every x ≁ x_2 has degree q−1 and no common neighbour with x_2. If y' ≠ y is bad too, take a neighbour x of y' in B−y; x ≁ x_2, x ≠ x_2, so in B−y' the degree of x is q−1, and in B it is at least q. Contradiction. So x_2 and the bad vertex add at most 1 each. If x_3 ∉ Z: 2qr+2 ≤ (3q−2)+(q+1)+(r−2)(2q−1)+2 = 2qr−r+3. If x_3 ∈ Z: ≤ 2q+(r−1)(2q−1)+2 = 2qr−r+3. So r ≤ 1.

**Case 3: x_2, x_3 ∈ B.** V is normal.
 (i) x_2 has only one neighbour z in V. B−x_2 is q-colourable (`oneHigh`). z ∉ Z by V1. z has at most q−1 other neighbours, so it goes into a free class; V−z+x_2 is the accessible class of a new state, which is in Case 1.
 (ii) x_2 has two, so e(x_2) ≤ 2q−2, and x_3 has only one. B−x_3 is q-colourable (`oneHigh`); as in (i) we reach Case 2.
 (iii) Both have at least two: e(x_2) ≤ 2q−2, e(x_3) ≤ 2q−3. Every B−y is q-colourable (`twoHigh` with q for m). There are no bad vertices and no solo high ones: 2qr+2 ≤ (q+1)+(r−1)(2q−1) = 2qr−r−q+2. Contradiction.

**Case 4: x_2, x_3 ∈ V.** B is normal, all good. If some vertex of Z∩V is normal: 2qr+2 ≤ (3q−1)+(3q−2)+(q+1)+(r−3)(2q−1) = 2qr−r+q+1. If only high vertices of V are in Z, the sum is at most the same (replace 3q−1 by 2q+1 or 3q−2 by 2q and q+1 by 2q−1). So r ≤ q−1 = m−3. ∎

## Two or more accessible classes

W is *avoidable* if every other accessible class of size r reaches Z without W. (There is one: a class at largest distance.)

**Lemma Q.** Let all classes of size r be accessible (q = 1 in the notation of the potential: X_0 is the only other class). Then every avoidable class contains x_2 or x_3.
*Proof.* Let W be avoidable and normal. X_0 is independent and disjoint from Z; each y ∈ X_0 has a neighbour in each of the p−1 classes of size r, so a normal y has exactly one in each. Let z ∈ W be solo for y. Then z ∉ Z, and z has a neighbour in each other class X of size r: otherwise y → W, z → X, shift from X to Z avoiding W. So z has at most p−1−(p−2) = 1 neighbour in X_0. If b vertices of X_0 are not solo-partnered in W, then W has b−1 vertices that are not solo. So b ≥ 1, and such a y has two neighbours in W, both not solo, so b ≥ 3. But these y are x_2 or x_3. ∎

So at most two classes are avoidable there, and `inside` (Theorem E) does not apply when both contain a high vertex.

## What is left
1. (I): a(c) ≥ 2 with x_2, x_3 both high. m = 5 is the first case: 2 or 3 accessible classes of size r. For m = 4 this is Lemma A; its proof uses that a solo vertex has at most two neighbours in X_0, which fails for x_2, x_3 when m ≥ 5.
2. (II): 3 ≤ r ≤ m−3, for each m finitely many graphs, first (r,m) = (3,6).
