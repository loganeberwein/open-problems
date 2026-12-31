# Reducibility lemmas for c₅ = 3/16 (Lean-ready statements and proofs)

Author: Logan Eberwein, Independent Researcher (ORCID 0009-0004-5650-9313). Status line for every item: PROVED (complete proof below) or OPEN.

## Setting and notation

H = (V, E) is a finite 5-uniform hypergraph; E is a finite family of 5-element subsets of V (repeated edges allowed). d(v) is the degree. Q = {v : d(v) = 4}. The weights are a₀ = 0, a₁ = 25/9, a₂ = 26/9, a_d = 3 for d ≥ 3, and W_u(H) = Σ_v a_{d(v)} + 3|E|. P(W_u) is the statement 16τ(H) ≤ W_u(H) for every H with Δ(H) ≤ 4 (isolated vertices allowed). A *Q-cycle of length ℓ ≥ 2* is a sequence of distinct vertices v₁,…,v_ℓ ∈ Q and distinct edges e₁,…,e_ℓ with v_i, v_{i+1} ∈ e_i (indices mod ℓ). For Y ⊆ V: E_Y = edges meeting Y; k_w = |{e ∈ E_Y : w ∈ e}| for w ∉ Y; ρ(Y) = Σ_{e∈E_Y}(|e ∩ Y| − 1); f_d(k) = a_d − a_{d−k}; margin(Y) = W_u(H) − W_u(H−Y) − 16|Y|, where H−Y has vertex set V∖Y and edge set E∖E_Y. Y is *strongly independent* if ρ(Y) = 0, that is, no edge contains two vertices of Y.

Table (ninths): f₄(1..4) = (0,1,2,27); f₃(1..3) = (1,2,27); f₂(1..2) = (1,26); f₁(1) = 25. φ_d(k) = (k−1) − f_d(k): φ₄ = (0,8,16,0), φ₃ = (−1,7,−9), φ₂ = (−1,−17), φ₁ = (−25).

## Lemma 1 (gain formula). PROVED
W_u(H) − W_u(H−Y) = Σ_{y∈Y} a_{d(y)} + 3|E_Y| + Σ_{w∉Y} f_{d(w)}(k_w), and f_d(k) ≥ 0 for 0 ≤ k ≤ d.
Proof. In H−Y each w ∉ Y has degree d(w) − k_w, and the deleted edges are exactly E_Y, each counted once however many Y-vertices it holds. Isolated survivors have weight a₀ = 0. Nonnegativity: a is nondecreasing. ∎

## Lemma 2 (reducibility criterion). PROVED
If H is a counterexample to P(W_u) with |V| minimal, then margin(Y) < 0 for every nonempty Y ⊆ V. Moreover Δ(H) ≤ 4 can be assumed for the main theorem since a vertex of degree ≥ 5 has margin ≥ 3 + 15 − 16 > 0, and P(W_u) implies 16τ ≤ 3(n + m) because a_d ≤ 3.
Proof. τ(H) ≤ |Y| + τ(H−Y), H−Y has fewer vertices and Δ ≤ 4, so 16τ(H) ≤ 16|Y| + W_u(H−Y) = W_u(H) − margin(Y). ∎

## Lemma 3 (degree-4 form). PROVED
If Y ⊆ Q then margin(Y) = −|Y| − 3ρ(Y) + Σ_{w∉Y} f_{d(w)}(k_w). For general Y each y contributes a_{d(y)} + 3d(y) − 16 ∈ {−1, −4, −64/9, −92/9} for d(y) = 4, 3, 2, 1 in place of −1.
Proof. Σ_{y∈Y} d(y) = Σ_{e∈E_Y} |e∩Y| = |E_Y| + ρ(Y); substitute into Lemma 1 with a₄ = 3. ∎

## Lemma 4 (cycle-count identity). PROVED
Let Y ⊆ Q, W′ = {w ∉ Y : k_w ≥ 1}, and Γ the bipartite incidence graph between Y ∪ W′ and E_Y, with β = |E(Γ)| − |V(Γ)| + comp(Γ). Then margin(Y) = β − comp(Γ) − 4ρ(Y) − Σ_{w∈W′} φ_{d(w)}(k_w). If Γ is a forest and W′ ⊆ Q then margin(Y) ≤ −1.
Proof. |E(Γ)| = 5|E_Y| and Σ_{w∈W′} k_w = 4|E_Y| − ρ, so Σ_{w∈W′}(k_w − 1) = β − comp + |Y| − ρ; substitute into Lemma 3. For the corollary use φ₄ ≥ 0. Repeated choices of the same vertex are one element of Y; a vertex isolated through several edges has k_w = d(w); copies of the thinning process are not vertices of H and do not appear. ∎

## Lemma 5 (isolation lemma). PROVED
Let Y ⊆ Q be strongly independent and I ⊆ V∖Y with every vertex of I of degree d_I ∈ {3,4} and every edge at a vertex of I meeting Y. If |Y| ≤ 3|I| then margin(Y) ≥ 0, so a minimal counterexample contains no such pair (Y, I).
Proof. margin = −|Y| + Σ_w f ≥ −|Y| + Σ_{x∈I} f_{d(x)}(d(x)) = −|Y| + 3|I|. ∎

## Lemma 6 (walk lemma). PROVED
If v₀ e₁ v₁ … e_ℓ v_ℓ = v₀ is a closed walk with all v_i ∈ Q, v_{i−1} ≠ v_i and e_i ≠ e_{i+1} (cyclically), then H has a Q-cycle of length ≤ ℓ.
Proof. In the incidence graph of H restricted to Q ∪ E this is a cyclically non-backtracking closed walk of length 2ℓ. Such a walk in a forest is impossible (at a support vertex farthest from v₀ the walk must reverse). Hence its support contains a cycle, of length 2ℓ′ ≤ 2ℓ with ℓ′ ≥ 2, which is a Q-cycle of length ℓ′. ∎

## Lemma 7 (blocking lemma). PROVED
If H has no Q-cycle of length 2 or 3, o ∈ Q and g ∈ E with o ∉ g, then at most one vertex of g ∩ Q shares an edge with o.
Proof. Two such vertices c, c′ joined to o by one edge give a Q-cycle (c, c′) of length 2 through g and that edge; by two different edges h, h′ they give the Q-cycle c h o h′ c′ g of length 3. ∎

## Theorem 8 (shortest cycle of length ≥ 6). PROVED
Assume Δ ≤ 4 and C = x₁ f₁ x₂ … x_L f_L x₁ is a Q-cycle of minimum length L ≥ 6. Let I = {x₂, x₄, …, x_L} for even L and I = {x₂, x₄, …, x_{L−1}, x_L} for odd L. Assume (A_L): every edge at a vertex x ∈ I other than the two cycle edges at x contains a vertex of Q∖{x}, and for odd L the edge f_{L−1} contains a vertex z ∈ Q∖{x_{L−1}, x_L}. Then some nonempty Y has margin(Y) ≥ 0.
Proof. Y = (odd-indexed cycle vertices not in I) ∪ {z if L odd} ∪ (one chosen Q-vertex, a killer, from each non-cycle edge at each x ∈ I). |Y| ≤ 3|I|. Each x ∈ I lies on exactly two cycle edges (a third gives a shorter Q-cycle by Lemma 6), both meet Y, and its other two edges contain killers, so all four edges at x meet Y. Y ∩ I = ∅ and ρ(Y) = 0: two Y-vertices in a common edge h, or a Y-vertex in I, give a closed walk as in Lemma 6 of length 1 + d (chord), 2 + d (killer or z with a cycle vertex), or 3 + d (killer with killer or with z), d a distance along C between the anchors; every such length is ≤ 3 + ⌊L/2⌋ < L for L ≥ 7, and ≤ 5 for L = 6 since the vertices of I are pairwise at distance 2. Degenerate coincidences (h equal to a killer's edge or a cycle edge, a killer equal to a cycle vertex, one vertex in two killed edges at the same x) give a strictly shorter walk of the same list or a Q-cycle of length 2. Lemma 5 applies. ∎

## Theorem 9 (L = 4). PROVED
Assume C = x₁x₂x₃x₄ is a shortest Q-cycle, L = 4, every non-cycle edge at x₂ has ≥ 3 vertices of Q∖{x₂} and every non-cycle edge at x₄ has ≥ 1 vertex of Q∖{x₄}. Then some Y has margin ≥ 0.
Proof. I = {x₂, x₄}, Y = {x₁, x₃} ∪ killers. By Lemma 6 all conflicts have walks of length 3 except killer(x₂)–killer(x₄) (length 5). Choose x₄'s two killers first; by Lemma 7 they exclude ≤ 2 candidates of each edge at x₂ (a candidate equal to one of them is allowed). |Y| ≤ 6 = 3|I|, Lemma 5. ∎

## Theorem 10 (L = 5). PROVED
Assume C = x₁…x₅ is a shortest Q-cycle, the interior of f₄ and every non-cycle edge at x₄ and at x₅ each contain ≥ 3 vertices of Q (other than their cycle vertex), and every non-cycle edge at x₂ contains ≥ 1. Then some Y has margin ≥ 0.
Proof. I = {x₂, x₄, x₅}, Y = {x₁, x₃, z} ∪ killers. All conflict walks have length ≤ 4 except killer(x₂)–z and killer(x₂)–killer(x₄ or x₅), length 5; a killer of x₂ inside f₄ gives a walk of length 4, so x₂'s killers c₁, c₂ lie outside f₄. Choose c₁, c₂ first, then z, then the killers of x₄, x₅, each avoiding ≤ 2 excluded candidates (Lemma 7). |Y| ≤ 9 = 3|I|, Lemma 5. ∎

## Lemma 11 (pair isolation; the family that rescues L = 3 in all searches). PROVED
Let u, v ∈ Q share an edge f and let N(u,v) be the set of edges containing u or v. If a strongly independent Y ⊆ Q∖{u, v} meets every edge of N(u,v) and |Y| ≤ 6, then margin(Y) ≥ 0.
Proof. Lemma 5 with I = {u, v}. ∎
Remark. If Q has no 2-cycle, |N(u,v)| = 7, so Y needs a vertex meeting two edges of N(u,v) other than through f ("double hitter"). Every double hitter y lies on a Q-triangle u, v, y or on f. The apex construction for a triangle uvw (Y = {w} ∪ {a vertex of f} ∪ one killer per remaining edge) is the case where w is the double hitter.

## Proposition 12 (Lemma 11 alone does not settle L = 3). COMPUTED (not a Lean theorem)
There is a 5-uniform hypergraph H with Δ ≤ 4, no Q-cycle of length 2, and a Q-triangle T = x₁x₂x₃, such that for none of the three pairs {u, v} ⊂ T does a set Y as in Lemma 11 exist. The core has 60 vertices and 47 edges, listed in L3_lemma11_counterexample.txt. Every core vertex of degree < 4 is completed to degree 4 by pendant trees on fresh vertices, so every vertex within distance 2 of T has degree 4. Verification: for each pair, the 0/1 program "y_v ∈ {0,1} on the 22 degree-4 candidates; Σ_{v∈e} y_v ≥ 1 for each of the 7 edges at u or v; Σ_{v∈e} y_v ≤ 1 for every edge e; Σ y_v ≤ 6" is infeasible. The LP relaxation is feasible, so no Farkas certificate exists; the certificate is the complete search tree, given in L3_prop12_certificate.txt (57, 64 and 66 nodes for the three pairs). Each node names the edge that kills the branch, so the tree can be checked by hand. HiGHS and an independent exhaustive search agree.
This H is still reducible: Y = {x₂, q₃, v₄₅, v₄₃} is strongly independent and isolates the three degree-4 vertices c₃′, c₂, c₂′ (none of them on T), so margin(Y) ≥ 3·3 − 4 = 5 by Lemma 5 (exact margin 59/9). Consequently a proof of the L = 3 case must use isolated sets not contained in a single shortest triangle.

## Theorem 13 (L = 3, locally unique triangle). PROVED
Assume H has no Q-cycle of length 2, T = x₁x₂x₃ is a Q-triangle with edges f₁ ∋ x₁,x₂; f₂ ∋ x₂,x₃; f₃ ∋ x₃,x₁, and write g₂, g₂′ (resp. g₃, g₃′) for the other two edges at x₂ (resp. x₃). Let N(T) be the set of vertices sharing an edge with a vertex of T. Assume (U₃): every Q-triangle other than T is disjoint from T ∪ N(T). Assume also that f₂ contains a vertex of Q∖{x₂, x₃}, that each of g₃, g₃′ contains a vertex of Q∖{x₃}, and that each of g₂, g₂′ contains at least three vertices of Q∖{x₂}. Then some Y has margin(Y) ≥ 0.
Proof. Y = {x₁, z, c, c′, d, d′} with z ∈ f₂ ∩ Q∖{x₂,x₃}, d ∈ g₃, d′ ∈ g₃′ chosen first, then c ∈ g₂, c′ ∈ g₂′, I = {x₂, x₃}. The four edges at x₂ are met by x₁ (f₁), z (f₂), c, c′; the four at x₃ by x₁ (f₃), z, d, d′. No candidate equals a vertex of T (a 2-cycle would follow). If two vertices of Y share an edge h, one of the following Q-triangles different from T and meeting T ∪ N(T) exists, contradicting (U₃): x₁–z gives (x₁, z, x₂) via h, f₂, f₁; x₁–c gives (x₁, c, x₂) via h, g₂, f₁; x₁–d gives (x₁, d, x₃); z–c gives (z, c, x₂) via h, g₂, f₂; z–d gives (z, d, x₃); c–c′ gives (c, c′, x₂); d–d′ gives (d, d′, x₃); in each case a coincidence among the listed edges gives a Q-2-cycle instead. The only remaining pairs are c or c′ against d or d′. A vertex o ∈ {d, d′} shares an edge with at most one vertex of g₂ ∩ Q other than o itself: two such vertices give a Q-2-cycle or a Q-triangle through a vertex of N(T). So d, d′ exclude at most two of the at least three candidates of g₂ and of g₂′ (a candidate equal to d or d′ is allowed and only shrinks Y). Hence ρ(Y) = 0, |Y| ≤ 6 = 3|I|, and Lemma 5 applies. ∎

## Theorem 14 (L = 2, locally unique 2-cycle). PROVED
Assume u, v ∈ Q share s ≥ 2 edges, let g₁, …, g_t (t = 4 − s) be the edges at v not containing u, and assume (U₂): v lies on no Q-triangle, and no Q-2-cycle other than {u, v} has a vertex in g₁ ∪ … ∪ g_t. Assume each g_i contains a vertex of Q∖{v}. Then some Y has margin(Y) ≥ 0.
Proof. Y = {u, c₁, …, c_t} with c_i ∈ g_i ∩ Q∖{v}, I = {v}; |Y| ≤ 3. Every edge at v contains u or some c_i. If u and c_i share an edge h, then h ∋ v gives the Q-2-cycle {v, c_i}, and otherwise (u, c_i, v) is a Q-triangle through v. If c_i and c_j (i ≠ j) share an edge, or c_i = c_j, the same alternatives give a Q-2-cycle {v, c} or {c_i, c_j} meeting g_i, or a Q-triangle through v. All are excluded by (U₂), so ρ(Y) = 0 and Lemma 5 applies (margin ≥ 3 − |Y| ≥ 0). ∎

## Lemma 15 (single-vertex reductions). PROVED
If v ∈ Q and Σ_{w ∉ {v}} f_{d(w)}(k_w) ≥ 1 for Y = {v}, then margin({v}) ≥ 0. In particular this holds if some edge at v contains a vertex of degree 1 (f₁(1) = 25/9), or if, counted with multiplicity, at least 9 incidences join v to vertices of degree 2 or 3 (each contributes at least 1/9).
Proof. Lemma 3 with Y = {v}: margin = −1 + Σ f. ∎

## Theorem 16 (L = 3, avoiding triangle vertices). PROVED
Assume H has no Q-2-cycle and T = x₁x₂x₃ is a Q-triangle (edges f₁ ∋ x₁,x₂; f₂ ∋ x₂,x₃; f₃ ∋ x₃,x₁; other edges g₂, g₂′ at x₂ and g₃, g₃′ at x₃). Let Z be the set of vertices outside T that lie on some Q-triangle other than T. Assume f₂ contains a vertex of Q∖(Z ∪ T), each of g₃, g₃′ contains a vertex of Q∖(Z ∪ {x₃}), and each of g₂, g₂′ contains at least three vertices of Q∖(Z ∪ {x₂}). Then some Y has margin(Y) ≥ 0. (Theorem 13 is the case Z ∩ N(T) = ∅. The labelling of T is free, so it suffices that the hypotheses hold for one of the three choices of x₁.)
Proof. Y = {x₁, z, d, d′, c, c′}, with z ∈ f₂, d ∈ g₃, d′ ∈ g₃′, c ∈ g₂, c′ ∈ g₂′, all in Q∖Z, chosen in this order; skip an edge already met by Y (this only shrinks Y). I = {x₂, x₃}. Every pair from Y other than (c or c′, d or d′) that shares an edge h yields, by the list in Theorem 13's proof, a Q-triangle other than T containing a vertex of Y∖{x₁}, which would then lie in Z; coincidences yield a Q-2-cycle. For the remaining pairs: if two candidates c₁, c₂ of g₂ share edges with d, then (c₁, d, c₂) is a Q-triangle (or a 2-cycle appears), putting d ∈ Z. So d and d′ each exclude at most one candidate of g₂ and of g₂′, and at least one admissible c and c′ remains. ρ(Y) = 0 and |Y| ≤ 6 = 3|I|; Lemma 5 applies. ∎

## Theorem 17 (L = 3, one other triangle nearby). PROVED
Assume H has no Q-2-cycle, T is a Q-triangle, every vertex of T ∪ N(T) has degree 4, and at most one Q-triangle T′ ≠ T has a vertex in T ∪ N(T). Then some Y has margin(Y) ≥ 0.
Proof. |T ∩ T′| ≤ 2, so label T with x₁ ∉ T′. A Q-triangle has at most two vertices in one edge (three would give 2-cycles). Choose z ∈ f₂∖(T ∪ T′) (f₂ has three candidates) and d ∈ g₃∖(T′ ∪ {x₃}), d′ ∈ g₃′∖(T′ ∪ {x₃}) (four candidates each). Each pair among x₁, z, d, d′ that shares an edge yields a Q-triangle other than T through a vertex of T, hence equal to T′ and containing one of x₁, z, d, d′ ∉ T′, which is impossible. Choose c ∈ g₂ (skip if g₂ is met): a conflict with x₁ or z would give a triangle through x₁ or z equal to T′, impossible. d and d′ each exclude at most one candidate, since two candidates sharing edges with d give the triangle (c₁, d, c₂) = T′ ∋ d. So at least two candidates remain. Choose c′ ∈ g₂′: d and d′ exclude at most one each, and c excludes at most one, because a conflict c–c′ gives the triangle (c, c′, x₂) = T′, which determines c′. So at least one of the four candidates remains. ρ(Y) = 0, |Y| ≤ 6 = 3|I| with I = {x₂, x₃}; Lemma 5 applies. ∎

## Theorem 18 (L = 2, avoiding short-cycle vertices). PROVED
Assume u, v ∈ Q share s ≥ 2 edges and let g₁, …, g_t (t = 4 − s) be the edges at v not containing u. Let Z be the set of vertices other than u, v that lie on some Q-cycle of length 2 or 3. If each g_i contains a vertex of Q∖(Z ∪ {v}), then some Y has margin(Y) ≥ 0. (Theorem 14 is a special case; the roles of u and v may be exchanged.)
Proof. Y = {u, c₁, …, c_t} with c_i ∈ g_i ∩ Q∖(Z ∪ {v}), I = {v}, |Y| ≤ 3. Every conflict listed in Theorem 14's proof yields a Q-2-cycle or a Q-triangle containing some c_i, putting c_i ∈ Z. So ρ(Y) = 0 and Lemma 5 applies. ∎

## Lemma 19 (weighted isolation, for case (b)). PROVED
For any Y ⊆ V and any I ⊆ V∖Y such that every edge at a vertex of I meets Y: margin(Y) ≥ Σ_{x∈I} a_{d(x)} − Σ_{y∈Y}(16 − a_{d(y)} − 3d(y)) − 3ρ(Y). Here 16 − a_d − 3d = 1, 4, 64/9, 92/9 for d = 4, 3, 2, 1, and isolating a vertex of degree 1, 2, 3, 4 earns 25/9, 26/9, 3, 3.
Proof. Lemma 1, with Σ_y d(y) = |E_Y| + ρ(Y), f ≥ 0, and f_{d(x)}(d(x)) = a_{d(x)} for x ∈ I. ∎

## Theorem 20 (crowded edge, three apexes). PROVED
Assume H has no Q-2-cycle. Let u, v ∈ Q share the edge h. Call y ∈ Q an apex of (u, v) if y shares an edge e_y ≠ h with u and an edge e′_y ≠ h with v (so u, v, y form a Q-triangle). Suppose y₁, y₂, y₃ are apexes of (u, v), no two in a common edge, and h contains a vertex z ∈ Q∖{u, v} sharing no edge with any y_i. Then Y = {y₁, y₂, y₃, z} satisfies margin(Y) ≥ 2. More generally, a set S of pairwise non-adjacent apexes, together with z and one killer for each remaining edge at u and at v, has size 7 − |S|, so if it is strongly independent then margin ≥ |S| − 1.
Proof. y_i ∉ h, since otherwise u and y_i share h and e_{y_i}. The edges e_{y_i} are pairwise distinct (two apexes in one edge would share it), so they are the three edges at u other than h; likewise e′_{y_i} at v. Hence every edge at u or v meets Y. No two of y₁, y₂, y₃ share an edge, and z shares none with them, so Y is strongly independent. Lemma 5 with I = {u, v}: margin ≥ 6 − 4 = 2. The general count is the same: z meets h, each apex meets one edge at u and one at v, and each killer meets one edge, so |Y| = 1 + |S| + 2(3 − |S|) = 7 − |S| and margin ≥ 6 − |Y| = |S| − 1. ∎
Proposition 12's configuration contains this structure: u = q₃, v = b₃, h = {v₃₈, b₃, v₄₉, u₂, q₃}, apexes x₃, v₅₂, v₅₉, z = u₂, margin 2.

## Theorem 21 (crowded edge, blocked, one fully blocked z). PROVED
Setting of Theorem 20 with three pairwise non-adjacent apexes S = {y₁, y₂, y₃} of (u, v), h = {u, v, z₁, z₂, z₃} with z₁, z₂, z₃ ∈ Q. Suppose z_j shares an edge with each of y₁, y₂, y₃, and some z_k (k ≠ j) shares an edge with exactly one vertex of S. Then Y = S ∪ {z_k} satisfies margin(Y) ≥ 2.
Proof. I = {u, v, z_j}. The edges at u are h and e_{y₁}, e_{y₂}, e_{y₃}; those at v are h and e′_{y_i}. The edges at z_j are h and the three edges g_i ∋ z_j, y_i, which are distinct (two apexes in one edge would share it) and different from h (y_i ∉ h). So every edge at I meets Y, since h ∋ z_k. Edges with two vertices of Y: none contains two y's; h contains only z_k from Y; exactly one edge contains z_k and a y. So ρ(Y) = 1. By Lemma 3 (equivalently Lemma 19), margin ≥ −|Y| − 3ρ + 3|I| = −4 − 3 + 9 = 2. ∎

## Computation: the blocked three-apex core (exact enumeration)
Model: h = {u, v, z₁, z₂, z₃}, S = {y₁, y₂, y₃} as above, and a 0/1 matrix M (M_{ji} = 1 when z_j and y_i share an edge). Column sums are ≤ 2 (degree of y_i), and row sums are ≥ 1, meaning every z is blocked. There are 174 such M. For each, all I ⊆ {u, v, z₁, z₂, z₃}, Y_S ⊆ S and Y_Z ⊆ {z_k} ∖ I were enumerated, scoring 3|I| − |Y| − 3ρ.
- Using only the core, so the score is exact: 36 patterns have a certificate with margin ≥ 0. These are exactly the patterns of Theorem 21. The other 138 have none.
- If every remaining edge gets one fresh killer that creates no conflict, every pattern reaches margin ≥ 2. Even then a single killer conflict (cost 3) can break it.
Consequence: a proof of the crowded case must use structure outside h ∪ S, namely killers or other pairs.

## Lemma 22 (two killers at the same vertex never block each other). PROVED
Assume H is linear on Q (no two Q-vertices share two edges) and has degree ≤ 4. Let e ≠ e′ be two edges through a vertex x of degree 4 (x ∈ Q), with e′∖{x} ⊆ Q. (Correction, found in formalization: the hypothesis x ∈ Q is necessary. A vertex of degree ≤ 3 may share two edges with a Q-vertex, so e ∩ e′ can contain x and a second vertex.) Then every a ∈ e∖{x} shares an edge with at most three vertices of e′∖{x}. Hence for every nonempty A ⊆ e∖{x} there are a ∈ A and b ∈ e′∖{x} sharing no edge.
Proof. e ∩ e′ = {x}, since two common vertices would give two shared edges (if both lie in Q) and e′∖{x} ⊆ Q. So a ∉ e′, and e contributes no vertex of e′∖{x}. Each of the at most three other edges at a meets e′ in at most one vertex: two common vertices would be two Q-vertices of e′∖{x} sharing two edges, unless the edge is e′ itself, which is impossible since a ∉ e′. So a has at most three neighbours among the four vertices of e′∖{x}. ∎
Remark. For killer edges at two different isolated vertices, e ∩ e′ may be a vertex of e′∖{x′}, giving a a fourth neighbour; the lemma does not extend.
Audit of uses. Lemma 22 is cited only in the "killers needed" computation below, for killer edges at the isolated vertices u, v, z_j of the blocked three-apex core; all three are degree-4 vertices, so that use is valid. No theorem in this file depends on Lemma 22, and in particular it is not applied at isolated vertices of degree 3 (Lemma 19 allows those, but does not use Lemma 22).

## Computation: killers needed by the 138 blocked patterns (exact enumeration)
In the core model of Theorem 21, for the 138 patterns without a killer-free certificate:
- 108 patterns have a choice of (I, Y_core) needing exactly one killer, with slack 1 (3|I| − |Y_core| − 1 − 3ρ_core = 1).
- 24 patterns need two killers, with slack 1.
- 6 patterns need two killers, with slack 0.
Consequently, in every pattern the only possible obstruction is core blocking: every Q-candidate of a needed killer edge shares an edge with a vertex of Y_core. Killer-against-killer conflicts are harmless when the two killer edges lie at the same isolated vertex (Lemma 22). When they lie at different isolated vertices, one such conflict costs 3 and exceeds the slack.

## Verdicts on probabilistic and transversal methods (for the record)
- First moment with uniform killers: per killer pair, the conflict probability can be 3/4 (each of 4 candidates adjacent to 3 of the other 4), above the 2/3 that slack 2 allows. Single-killer patterns involve no randomness.
- Lovász local lemma: the same probabilities, 3/4, violate e·p·(d + 1) ≤ 1 for every d ≥ 0.
- Haxell's theorem (an independent transversal exists if every part has size ≥ 2Δ): parts have size ≤ 4 while Δ can be 3 or more, so the hypothesis fails.
- Fractional relaxation: it certifies only what the deterministic counts above already give.
None of these closes a pattern without a bound on core blocking.

Proposition 12's bad maximizing pair (x₁, x₂) is rescued by allowing I anywhere in h: I = {x₁, c₃, c₃′}, Y = {q₁, x₃, a₂′, v₃₉, u₁₀}, ρ = 0, so 3|I| − |Y| = 4 (exact ILP over I ⊆ h, Y ⊆ Q within distance 3 of h).

## Structure of a minimal counterexample (summary of what is proved)

Let H be a counterexample to P(W_u) with |V| minimal. Then (PROVED, Lemmas 1–5 and Theorems 8–21; Theorem C and Lemma W from the earlier Lean development):
1. Δ(H) ≤ 4, and no nonempty Y has margin(Y) ≥ 0. In particular H contains no strongly independent Y ⊆ Q and set I fully met by Y with |Y| ≤ 3|I| (Lemma 5), and no Y as in Lemmas 15 and 19 with nonnegative bound.
2. Q spans a Berge cycle of length at most 10 (otherwise Theorem C and Lemma W give 16τ < W_u). Let L be the length of a shortest one and C such a cycle.
3. If L ≥ 6, some edge required by Theorem 8 at a vertex of I contains no Q-vertex other than its I-vertex (or, for odd L, f_{L−1} has no admissible z). If L = 4 or 5, a required edge has fewer than three Q-vertices besides its cycle vertex (Theorems 9, 10). In each case a vertex of degree ≤ 3 lies within distance 2 of C (case (b)).
4. If L = 3, every Q-triangle T has: some required edge with too few Q-vertices outside Z (Theorem 16 fails for all three labellings); at least two other Q-triangles meeting T ∪ N(T), or a vertex of degree ≤ 3 in T ∪ N(T) (Theorem 17 fails); and, for every Q-edge pair (u, v) with three compatible apexes, every vertex of h∖{u, v} is blocked (Theorem 20), with no z adjacent to all three apexes beside a z adjacent to exactly one (Theorem 21). Proposition 12 shows that isolating two vertices of T can be impossible, while the configuration is still reducible.
5. If L = 2, for every 2-cycle {u, v} and either labelling, some edge at v not containing u has all its Q-vertices on Q-cycles of length ≤ 3 (Theorem 18 fails).
What remains to exclude: configurations with crowded triangles (L = 3), crowded 2-cycles (L = 2), and low-degree vertices near a shortest cycle (case (b)).

## The connected constant q(5)

Definitions as in the Tuza paper: q(5) is the least q with τ ≤ q(n + m) + o(n + m) for all connected 5-uniform hypergraphs, and Φ(H) = 3(n + m) − 16τ.

### Proposition Q1 (exact reformulation). PROVED
q(5) = 12/65 if and only if every connected 5-uniform hypergraph H satisfies 65τ ≤ 12(n + m) + 3, equivalently τ(H) ≤ 4Φ(H) + 3.
Proof. If the inequality holds, then τ ≤ (12/65)(n + m) + 3/65, so q(5) ≤ 12/65, and q(5) ≥ 12/65 holds by the F-chains. Conversely, if a connected G has t = τ(G), s = n + m and 65t ≥ 12s + 4, the linking lemma (4k + 1 copies, k linking edges) gives connected hypergraphs with τ/(n + m) → 4t/(4s + 1) > 12/65. The equivalence of the two forms: 12s = 4(3s) = 4(16τ + Φ) = 64τ + 4Φ, so 12s + 3 − 65τ = 4Φ + 3 − τ. ∎
So beyond the c₅ statement Φ ≥ 0, q(5) = 12/65 requires that a connected hypergraph close to tightness has small τ: Φ = 0 forces τ ≤ 3, Φ = 1 forces τ ≤ 7, and so on. F and F′ (Φ = 0, τ = 3) are the equality cases.

### Proposition Q2 (the separating shapes for τ ≤ 9). PROVED, given the Lean theorem that 16τ ≤ 3(n + m) whenever τ ≤ 9
A connected H with τ ≤ 9 and τ > 4Φ + 3 has (τ, n + m) ∈ {(6, 32), (8, 43), (9, 48)}. Such an H also satisfies the following.
- It is edge-critical and vertex-critical, has no isolated vertex, and has Δ ≤ 4. Deleting an edge that keeps τ gives Φ − 3 < 0. Deleting a vertex v that keeps τ gives Φ − 3 − 3d(v) < 0; when τ drops, Φ(H − v) = Φ + 13 − 3d(v) ≥ 0, which requires d(v) ≤ 4 for Φ ≤ 1.
- For (6, 32): every pair {u, v} met by at least 4 edges lies in a common minimum transversal, since otherwise Φ(H − {u, v}) = 16 − 6 − 3·|E_u ∪ E_v| < 0. Likewise every triple met by at least 8 edges does.
- (n, m) lies in {(20, 12), (19, 13), (18, 14)} for τ = 6; in {(28, 15), …, (24, 19)} for τ = 8; and in {(30, 18), …, (27, 21)} for τ = 9. Here m ≥ … comes from 18τ ≤ 3n + 4m (Theorem 1), and m ≤ … from 5m ≤ 4n (Δ ≤ 4).
Proof. Φ = 3(n + m) − 16τ ≥ 0, and 3(n + m) = 16τ + Φ forces 16τ + Φ ≡ 0 (mod 3). For τ ≤ 9 the only pairs with 0 ≤ Φ < (τ − 3)/4 meeting this congruence are (τ, Φ) = (6, 0), (8, 1) and (9, 0). The remaining items are the stated deletion counts, each of which applies Φ ≥ 0 to a subhypergraph with τ ≤ 9. ∎
Consequence. For connected hypergraphs with τ ≤ 9, the inequality of Proposition Q1 is equivalent to the non-existence of the 13 shapes listed above.

### Computation status. OPEN
SAT encoding: incidence matrix, edges of size 5, degrees in [1, 4], τ ≥ 6 (every 5-set misses an edge), vertex- and edge-criticality witnesses, the pair condition of Q2, connectivity by layered reachability, and double-lex symmetry breaking (rows and columns are both fully symmetric).
- Calibration: at (10, 6, τ ≥ 3) it finds F; at (9, 7) it is UNSAT, matching the earlier classification.
- The three τ = 6 shapes have about 1 million clauses each. They did not finish in this session (more than 20 minutes each; the solver processes were stopped). The earlier 15-minute attempts on (20, 12) and (19, 13) without these constraints also timed out.

## The connected bound 65τ ≤ 12(n + m) + 3 under the reducibility method

### Lemma CET1 (criterion). PROVED
Let H be a connected counterexample to 65τ ≤ 12(n + m) + 3 with n + m minimal, and Y ⊆ V nonempty. Let r(Y) be the number of vertices and edges removed in passing to H − Y with its isolated vertices deleted (Y, the edges meeting Y, and the vertices left isolated), and let c′ be the number of nontrivial components of the result. Then 12·r(Y) < 65|Y| + 3(c′ − 1).
Proof. τ(H) ≤ |Y| + Σ_K τ(K) over the components K, each of which satisfies 65τ(K) ≤ 12(n(K) + m(K)) + 3 by minimality. ∎
For Y ⊆ Q and the weights 4·a (a the c₅ weights), the margin 12·r − 65|Y| − 3(c′ − 1) equals 4·margin_c5(Y) − |Y| − 3(c′ − 1). So every c₅ construction with margin 0 (Theorems 8–10, 13–18) fails here, while Theorems 20, 21 and the Proposition 12 rescue still give margin ≥ 0 when c′ = 1.

### Lemma CET2 (weight forcing). PROVED
Consider target inequalities of the form 65τ ≤ Σ_v a_{d(v)} + b·m + 3 with every weight ≤ 12 (so that they imply 65τ ≤ 12(n + m) + 3). Then F forces a₃ = b = 12, and the tight F-chains H_k force a₄ = a₅ = 12, so only a₁ and a₂ are free.
Proof. F has 10a₃ + 6b + 3 ≥ 195 with a₃, b ≤ 12, hence equality. The chains satisfy 65τ = 12(n + m) + 3 exactly and contain vertices of degree 4 (the end copies of the linking vertex) and of degree 5 (shared copies). Any weight below 12 at those degrees would break the inequality for large k. ∎
Scope. This rules out purely degree-weighted potentials combined with the existing reductions and the Theorem C / Lemma W global step. It does not rule out potentials with component, cycle or block terms.

### Lemma CET3 (degrees). PROVED
In a minimal counterexample to 65τ ≤ 12(n + m) + 3, every vertex has degree ≤ 5. A degree-5 vertex is a cut vertex whose deletion leaves at least 4 nontrivial components.
Proof. Deleting v gives r ≥ 1 + d(v). The criterion with c′ ≤ d(v) excludes d ≥ 6 (12·7 = 84 ≥ 65 + 3·5), and for d = 5 requires 72 < 65 + 3(c′ − 1), i.e. c′ ≥ 4. ∎

### Lemma CET4 (Lemma W cannot give the connected bound). PROVED
For a 4-regular H, 65τ ≤ 12(n + m) + 3 requires τ ≤ (21.6n + 3)/65 ≈ 0.3323n. Lemma W gives 16τ ≤ 3(n + m) − (8|X| − n)/9 for a strongly independent X ⊆ Q. Reaching the connected bound this way needs |X| ≥ 0.2185n. But each vertex of X lies in 4 edges and no edge contains two vertices of X, so 4|X| ≤ m = 4n/5, i.e. |X| ≤ n/5. ∎
The random-greedy global step (greedy.md) has slack about 0.04n there instead.

## Open items

Evidence for the crowded L = 3 case (COMPUTED, not proved; random generation, not exhaustive). (i) In 1,030 random crowded configurations (Theorems 16 and 17 fail for every labelling of T), a Lemma 5 set always exists within distance 2 of T, with 3|I| − |Y| ≥ 9, and always one with |I| ≤ 2. (ii) "Some triangle within distance 2 satisfies Theorem 16 or 17" is false: Proposition 12 (345 triangles, none) and 7 of 347 random crowded configurations. (iii) Extremal choice: over adjacent pairs (u, v) maximizing the number of pairwise non-adjacent apexes, some maximizing pair admitted a Lemma 11 set in Proposition 12 (23 of 24 maximizing pairs) and in all 243 random crowded configurations (there, every maximizing pair did). In Proposition 12 one maximizing pair fails, so the statement must be "some maximizing pair".


OPEN (a), L = 3, target in the form asked: every Q-triangle of a minimal violator has, within distance 2, a strongly independent Y ⊆ Q and a set I fully met by Y with |Y| ≤ 3|I|. Proved when the hypotheses of Theorem 16 or 17 hold. Not proved when two or more other triangles crowd T ∪ N(T) in a way that leaves fewer than three admissible candidates. Proposition 12 shows that I must then sometimes leave T. OPEN (a), L = 2: when the hypothesis of Theorem 18 fails. OPEN (b): the degree hypotheses fail; Lemma 19 is the accounting tool, with no general construction yet.
