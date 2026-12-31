# Random greedy as the global step for c₅ = 3/16 and q(5) = 12/65

Author: Logan Eberwein, Independent Researcher (ORCID 0009-0004-5650-9313). Each item is marked PROVED, COMPUTED or OPEN.

## Setting
H is a finite 5-uniform hypergraph. Give the vertices independent uniform labels λ(u) ∈ [0, 1], which are almost surely distinct. Random greedy processes vertices in increasing label and accepts u unless some edge e ∋ u has all of e ∖ {u} already accepted. Let I be the accepted set. Every edge has a vertex outside I, so V ∖ I is a transversal, and τ(H) ≤ E|V ∖ I| = Σ_v P(v ∉ I).

## Lemma G1 (deterministic local truncation, uniform over the outside). PROVED
For a fixed labelling define A₀ ≡ 1 and A_k(u) = 1 iff no edge e ∋ u has λ(w) < λ(u) and A_{k−1}(w) = 1 for every w ∈ e ∖ {u}. Let A(u) = 1 iff u ∈ I. Then, pointwise for every labelling:
(a) A₁ ≤ A₃ ≤ A₅ ≤ … ≤ A ≤ … ≤ A₄ ≤ A₂ ≤ A₀.
(b) A_k(v) depends only on the labels of vertices at distance ≤ k from v and on the edges containing a vertex at distance ≤ k − 1. Nothing outside this ball affects it.
(c) A_k(v) = A(v) once k exceeds the length of the longest label-decreasing path from v.
Consequently, for every odd k, P(v ∉ I) ≤ P(A_k(v) = 0). The right side is determined by the radius-k ball and holds whatever H looks like outside it.
Proof. Let T map a 0/1 vector B to T(B)(u) = 1 iff no edge e ∋ u has λ(w) < λ(u) and B(w) = 1 for all w ∈ e ∖ {u}. T is antitone: raising B can only create blocking edges. The greedy rule says A = T(A), because the status of each earlier vertex is final when u is processed. From A ≤ A₀ we get A₁ = T(A₀) ≤ T(A) = A, then A₂ = T(A₁) ≥ T(A) = A, and so on. From A₂ ≤ A₀ we get A₃ = T(A₂) ≥ T(A₀) = A₁, and by induction the odd sequence increases and the even one decreases. (b) holds by induction on k. (c): A_k(u) changes with k only through chains u = u₀, u₁, … with λ decreasing along consecutive edges; once k exceeds the longest such chain, A_k(u) = A_{k+1}(u) = A(u). ∎

## Lemma G2 (path-escape form). PROVED
With Δ ≤ 4, let D(v) be the set of vertices reachable from v by label-decreasing hyperpaths. Then A(v) is determined by H restricted to D(v). Since a decreasing path visits distinct vertices and there are at most 16·12^{R−1} hyperpaths of length R from v, P(D(v) ⊄ B_{R−1}(v)) ≤ ε_R := 16·12^{R−1}/(R + 1)!. This is below 10⁻³ only from R = 34 (6.4·10⁻⁴), so Lemma G1, which has no error term, is the usable form.

## Tree values (COMPUTED, grid quadrature; to be certified by outward rounding as for Theorem C)
On the infinite D-regular tree, write a₀(t) = t and a_k(t) = ∫₀ᵗ (1 − a_{k−1}(s)⁴)^{D−1} ds. Then P(A_k(v) = 0) = 1 − ∫₀¹ (1 − a_{k−1}(t)⁴)^D dt.

| D | k = 1 | k = 3 | k = 5 | k = 7 | limit | c₅ target (3/16)(1 + D/5) | q(5) target (12/65)(1 + D/5) |
|---|---|---|---|---|---|---|---|
| 3 | 0.3436 | 0.2731 | 0.2665 | 0.2663 | 0.2663 | 0.3000 | 0.2954 |
| 4 | 0.3822 | 0.3026 | 0.2919 | 0.2914 | 0.2914 | 0.3375 | 0.3323 |

So radius R = 3 already gives slack on trees: 0.035 (c₅) and 0.030 (q(5)) at D = 4, and 0.027 (c₅) and 0.022 (q(5)) at D = 3. R = 5 gives 0.046 and 0.040 at D = 4. A degree-5 vertex on the tree has limit 0.3119 against the q(5) allowance 0.3692. Simulation on random 4-regular hypergraphs with n = 200,000: 0.2915 (three runs).

## Per-vertex targets (PROVED as the reduction; the discharging itself is OPEN)
Since 5m = Σ_v d(v), we have 3(n + m)/16 = Σ_v (3/16)(1 + d(v)/5). So E|V ∖ I| ≤ 3(n + m)/16 follows from P(v ∉ I) ≤ (3/16)(1 + d(v)/5) at every v, or from any discharging rule that redistributes the per-vertex slack. Likewise for q(5) with (12/65)(1 + d(v)/5) and an extra +3 per component. Per-vertex targets alone fail. A degree-4 vertex all of whose neighbours have degree 1 has P(v ∉ I) = 1 − ∫₀¹(1 − t⁴)⁴ dt = 0.3822 > 0.3375. The degree-1 vertices there have P(u ∉ I) ≤ ∫₀¹ t⁴ dt = 0.2 < 0.225, so a rule that sends slack from low-degree vertices to their edges is needed.

## Global conjecture G and evidence (COMPUTED, not proved)
Conjecture G: every 5-uniform hypergraph with Δ ≤ 4 satisfies E|V ∖ I| ≤ 3(n + m)/16. Since degree ≥ 5 is reducible, G implies c₅ = 3/16.
- **Exact DP.** E[|V ∖ I|] computed exactly by dynamic programming over (processed set, accepted set).
  - F: exactly 3 (every maximal independent set of F has 7 vertices). F′: exactly 3.
  - X₉: 3.0000 (target 3.1875). A: 3.0154 (3.375). J: 4.0125 (4.3125). B: 4.1115 (4.6875).
- **Monte Carlo.** H*: 5.20 (6.00).
- **Annealing search over small hypergraphs.** n ≤ 13, m ≤ 10, Δ ≤ 4, 1,200–1,500 steps, several seeds. The largest excess E − 3(n + m)/16 is exactly 0, at (10, 6); every other shape is negative.
- **q(5) target.** For (12(n + m) + 3)/65 the same search also peaks at 0. But on the F-chains of the linking lemma, greedy exceeds the q(5) allowance: 15.009 > 15 (k = 1) and 27.014 > 27 (k = 2), while staying below the c₅ allowance. So for q(5), greedy must be combined with reductions at linking edges.

## Short cycles under greedy (COMPUTED, Monte Carlo of P(A₃(v) = 0), 6,000 samples, about ±0.012)
Configurations padded with depth-2 trees as in the reducibility searches:

| Configuration | Worst P(A₃ = 0) | c₅ target |
|---|---|---|
| isolated triangle | 0.289 | 0.3375 |
| isolated 2-cycle | 0.283 | 0.3375 |
| crowded Proposition 12 configuration (worst of 60 core vertices) | 0.321 | 0.3375 |

Short cycles lower P(v ∉ I) relative to the tree; they do not raise it. The parked obstruction of the reducibility programme (crowded triangles, L = 3) therefore appears harmless for the greedy step. The only per-vertex excess seen comes from low-degree neighbourhoods, and those vertices have slack to give.

## Next steps (OPEN)
1. Exact, outward-rounded values of P(A₃(v) = 0) (or A₅) for every radius-3 neighbourhood type with Δ ≤ 4, using the tree functions on the tree-like parts.
2. A discharging rule (edge-based: each vertex sends (target − P)/d(v) to each of its edges) with a proof that every edge ends nonnegative.
3. For q(5): combine with the linking-edge reductions (margin 9 − 3(c′ − 1)).

## v2 additions (26 Dec 2026)

### Conjecture G on larger hypergraphs (COMPUTED; Monte Carlo with 4σ bounds, exact DP where n ≤ 13)
- **Y₃₀**, rebuilt correctly: within-block rotation x ↦ 6⌊x/6⌋ + ((x mod 6) + r mod 6) of the four base sets, r = 0..5, no offset. This gives 24 edges, 4-regular, linear, τ = 8. E = 9.081 ± 0.001 against 3(n + m)/16 = 10.125.
- **Chains** (linking lemma with a distinct link vertex per copy, Δ ≤ 4). Excess: F (k = 1, 2) −0.180 and −0.357; F′ −0.188 and −0.367; X₉ −1.10 and −2.01; J −1.61 and −2.92; B −2.91; H* −3.91.
- **Gluings by one edge.** Excess: F + X₉ −0.36; F + J −0.46; F′ + X₉ −0.37; F′ + J −0.47.
- **Random 4-regular**, n = 20 to 40 (three each). Excess between −0.98 and −2.05.
- **Adversarial annealing**, n = 18 to 30, Δ ≤ 4, 16 runs. Largest excess −0.18, attained by two F's plus one edge.
No test reached excess > 0. The extremal structures are always disjoint tight blocks.

### Degree ≥ 5 for c₅ (PROVED)
Deleting a vertex of degree d ≥ 5 costs 16 in 16τ and lowers 3(n + m) by 3(1 + d) ≥ 18, so a minimal counterexample to 16τ ≤ 3(n + m) has Δ ≤ 4. No connectivity is involved, so the cut-vertex issue is specific to q(5). Hence Conjecture G (for Δ ≤ 4) implies c₅ = 3/16.

### Depth 3 is exact on the tight blocks (PROVED by exhaustive enumeration of all 10! label orders)
- F: E[#{v : A_k(v) = 0}] = 3.25, 2.75, 3, 3, … for k = 1, 2, 3, 4, …; every vertex has p₃(v) = 3/10.
- F′: total 3 for k ≥ 3. Per vertex: p₃ = 1105344/3628800 at vertices 2, 4, 7; 1074816/3628800 at vertex 3; 1082592/3628800 at the others.

### Proposition 12, crowded L = 3 (COMPUTED, randomized certificate)
With full degree-4 padding to depth 3 and 200,000 samples per vertex, the worst of the 60 core vertices has p₃ = 0.3107 ± 0.0010, against the target 0.3375. The earlier 0.321 came from degree-1 padding vertices at distance 2. Hoeffding: P(true value > 0.3307) < e⁻¹⁶⁰. This is not an exact rational certificate.

### Discharging
- **Equal-split rule.** σ(e) = Σ_{u∈e} (t(u) − p₃(u))/d(u). This FAILS exactly on F′: σ = −13/18900 on edges 01234, 23789, 34567 and +13/18900 on the other three (total 0). On 14 other families its minimum is ≥ +0.0037 (Monte Carlo, ±0.0007), and on chain(F′) it is −0.0004.
- **Transport rule (proposed, not proved).** Each vertex u splits its slack s(u) = t(u) − p₃(u) among its edges with weights w(u, e) ≥ 0, Σ_e w(u, e) = 1, chosen so that every edge balance Σ_{u∈e} w(u, e) s(u) is ≥ 0. Such weights exist on F′ (LP feasible). Exact condition (PROVED, Farkas plus layer-cake decomposition of the dual variable): such weights exist iff, for every set D of edges, the total surplus Σ s(u) over vertices u with s(u) > 0 meeting D is at least the total deficit Σ |s(u)| over vertices u with s(u) < 0 all of whose edges lie in D. Proof sketch: the Farkas dual says the weights fail to exist iff some y ≥ 0 on edges has Σ_{s(u)>0} s(u)·max_{e∋u} y_e < Σ_{s(u)<0} |s(u)|·min_{e∋u} y_e. Writing y = ∫₀^∞ 1[y ≥ λ] dλ turns both sides into integrals over the edge sets D_λ = {y ≥ λ}, so a violating y exists iff a violating indicator vector exists. What remains is to prove this Hall condition for every radius-3 neighbourhood type with Δ ≤ 4.

## v3 additions (29 Dec 2026)

### Infeasibility of enumerating radius-3 types (PROVED, counting)
A radius-3 ball with Δ ≤ 4 can have up to 1 + 16 + 192 + 2304 vertices, and its isomorphism types include every way edges among them can close cycles. There is no finite enumeration in practice. Exact order enumeration over a cyclic core needs |core|! orderings, which is feasible only for cores of about 10 or fewer interacting labels. Proposition 12's core has about 50.

### Exact tree formula (PROVED; exact rational arithmetic in scripts/exacttree.py)
For a tree-like radius-3 neighbourhood where v has degree d₀, each neighbour degree d₁ and each distance-2 vertex degree d₂:
- b(t) = ∫₀ᵗ (1 − s⁴)^{d₂−1} ds;
- c(t) = ∫₀ᵗ (1 − b(s)⁴)^{d₁−1} ds;
- p₃(v) = 1 − ∫₀¹ (1 − c(t)⁴)^{d₀} dt.
Mixed degrees replace each power by the product over the actual vertices. Monotonicity (PROVED, each step is monotone): p₃ increases with every d₂ and decreases with every d₁. So the worst tree-like case for v has all distance-2 degrees 4 and the lowest possible neighbour degrees.

Exact values (rationals computed exactly, shown to 12 digits), worst case d₂ = 4, homogeneous d₁:

| d₀ \ d₁ | 4 | 3 | 2 | 1 | target |
|---|---|---|---|---|---|
| 4 | 0.302568690423 | 0.331640373725 | 0.359001281235 | 0.382202111614 | 0.3375 |
| 3 | 0.252933767155 | 0.283659585864 | 0.315120754535 | 0.343589743590 | 0.3000 |
| 2 | 0.189857707740 | 0.219444071673 | 0.253510014618 | 0.288888888889 | 0.2625 |
| 1 | — | — | 0.159484145498 | 0.200000000000 | 0.2250 |

Tree-like deficits occur only for (d₀ ≥ 3, d₁ ≤ 2) and (d₀ = 2, d₁ = 1).

### Universal bound (PROVED, any hypergraph, cycles allowed)
v ∉ I requires some edge at v whose four other vertices all have smaller labels. So P(v ∉ I) ≤ 1 − ∫₀¹ (1 − t⁴)^{d(v)} dt, which is 1/5, 0.2889, 0.3436, 0.3822 for d = 1, 2, 3, 4. Only degree 1 is below its target this way: every degree-1 vertex has surplus ≥ 1/40 in every hypergraph.

### Cycles can create genuine deficits (PROVED, exact)
In F′ (3-regular) vertices 2, 4, 7 have p₃ = 1105344/10! ≈ 0.3046 > 0.3. The tree value for d₀ = d₁ = d₂ = 3 is 0.2731. So cyclic neighbourhoods can exceed both the tree value and the target, and no "cycles only help" lemma holds. Since F′'s total slack is exactly 0, any transport rule must balance F′ exactly (LP-feasible, shown in v2).

### Status
Items (2) and (3) are not done: no Hall/transport proof covers cyclic neighbourhoods, and the type list cannot be enumerated. The finite parts that are exact: the tree formula, monotonicity, the universal degree bound, and F and F′ by 10! enumeration.
