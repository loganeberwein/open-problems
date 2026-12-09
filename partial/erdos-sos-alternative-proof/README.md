# An alternative proof of the Erdős–Sós conjecture (unrefereed)

**Status of the problem.** The Erdős–Sós conjecture (every graph with average degree greater than k − 2 contains every tree on k vertices) was proved by Riordan and Scott in September 2026 ([arXiv:2609.15893](https://arxiv.org/abs/2609.15893)). This folder is **not** a claim of priority. It records an independent, much shorter argument found with Claude in December 2026, via a weighted statement about random vertex orderings. Its gluing and planting arguments differ from Riordan–Scott's.

**Verification status.**
- [Unrefereed claim] A complete written argument, checked line by line by a separate Claude instance (no error found; two exposition gaps flagged and fixed below) and by a third check that was also AI. This is NOT [Proved] in the human-expert sense. Provenance: found in a fresh chat running a /breakthrough skill that had been patched over about 39 earlier runs with knowledge of the Riordan–Scott proof, so some of its rules encode the skeleton of the proof (the two hard lemmas were not themselves in any rule). Do not cite as a proof until an expert has read it or it is formalised.
- [Computed] Every lemma was checked by exact computation on small cases (details at the end).
- **Not yet read by a human expert.** For an argument this short on a problem this famous, an error is a real possibility. An expert should start with Lemma P's reduction (each vertex picks a uniformly random earlier neighbour), where all graph-specific content sits.

---

**Theorem (Erdős–Sós).** If a graph G on n vertices has more than (k−2)n/2 edges, then G contains every tree with k vertices.

## Notation
- G is a finite simple graph with vertex set V, |V| = n, and d_v is the degree of v.
- A rooted tree is a pair (T, z) with z ∈ V(T).
- σ is a uniformly random ordering of V. S_v is the set of vertices before v in σ.
- v **completes** (T, z) if there is an embedding φ of T into G[S_v ∪ {v}] with φ(z) = v. Otherwise v **fails**.
- Q(T, z) := Σ_v (d_v + 1) · P(v fails (T, z)).

**Claim W.** For every graph G and every rooted tree (T, z) with k vertices, Q(T, z) ≤ (k − 1)·n.

**W implies the theorem.** If T is not a subgraph of G, every vertex fails for every σ. So Q = Σ_v (d_v + 1) = 2e + n, and W gives 2e + n ≤ (k−1)n, i.e. e ≤ (k−2)n/2.

## Hitting-time form
Fix a vertex v and let X = V ∖ {v}, N = |X| = n − 1. Let F_T = { Y ⊆ X : T embeds in G[Y ∪ {v}] with z ↦ v }. This family is closed upward.

Take a uniformly random ordering τ of X. Let h_v(T) be the least t such that the first t elements of τ form a set in F_T, with h_v(T) = N + 1 if there is no such t.

Since v's position in σ is uniform and independent of τ, v fails iff fewer than h_v(T) vertices precede it. Hence P(v fails) = E[h_v(T)]/n.

## Step 0
The one-vertex tree has Q = 0, so W holds.

## Decomposition
Every rooted tree with at least 2 vertices is one of two kinds.
- **Planted:** deg(z) = 1. Then T = plant(T0), where T0 = T − z is rooted at c, the unique neighbour of z.
- **Glued:** T = T1 ∘ T2. Here T1 and T2 are rooted trees with at least 2 vertices each, sharing only the root, and |T| = |T1| + |T2| − 1.

Budgets are additive in both cases: (|T0| − 1)n + n = (|T| − 1)n, and (|T1| − 1)n + (|T2| − 1)n = (|T| − 1)n. So W follows by induction on |T| from Lemmas G and P below.

## Lemma G (gluing, at one vertex)
For every v: P(v fails T1∘T2) ≤ P(v fails T1) + P(v fails T2). Equivalently, E[h(T1∘T2)] ≤ E[h(T1)] + E[h(T2)].

*Proof.*
1. For W ⊆ X, let Φ(W) := Σ_{s=0}^{|W|} p_s(W), where p_s(W) is the probability that a uniform s-subset U of W does not host T1 at v. Then Φ(W) is the expected hitting index of T1 at v when the elements of W are revealed in uniform random order, counting only vertices of W (with value |W| + 1 if T1 never appears).
2. For w uniform in W, a uniform s-subset of W ∖ {w} is a uniform s-subset of W when s ≤ |W| − 1. So E_w Φ(W ∖ {w}) = Φ(W) − p_{|W|}(W) ≤ Φ(W).
3. Let W_t be the set of unrevealed vertices after t steps of τ. By step 2, Φ(W_t) is a supermartingale.
4. Let τ2 = h(T2), a stopping time. On {τ2 ≤ N}, a copy of T2 rooted at v exists inside S_{τ2}. Let h′ be the number of further reveals until T1 rooted at v embeds using only v and vertices revealed after τ2. The two copies share only v, so h(T1∘T2) ≤ τ2 + h′.
5. If T1 never appears among the fresh vertices, h′ = |W| + 1 and the bound reads N + 1. On {τ2 = N + 1}, h(T1∘T2) = N + 1 = τ2.
6. By the strong Markov property of uniform orderings, E[h′ | F_{τ2}] = Φ(W_{τ2}).
7. Optional stopping at the bounded time min(τ2, N), together with Φ ≥ 0, gives E[h′·1{τ2 ≤ N}] ≤ Φ(X) = E[h(T1)].
8. Therefore E[h(T1∘T2)] ≤ E[h(T2)] + E[h(T1)]. ∎

Multiplying by (d_v + 1)/n and summing over v gives Q(T1∘T2) ≤ Q(T1) + Q(T2).

## Lemma P (planting)
Q(plant(T0), z) ≤ Q(T0, c) + n.

*Proof.*
1. v completes plant(T0) iff some earlier neighbour u of v is **ready**, meaning T0 embeds in G[S_v] with c ↦ u (such a copy avoids v automatically).
2. Weaken this: let v pick a uniformly random earlier neighbour (if it has one), and say v completes′ iff the picked neighbour is ready. Then P(v fails) ≤ P(v fails′).
3. Hence Q(plant) ≤ Σ_v (d_v + 1)·P(v has no earlier neighbour) + Σ_v (d_v + 1)·P(v picks some u that is not ready).
4. The first sum is Σ_v (d_v + 1)·1/(d_v + 1) = n.
5. Write the second sum as Σ_u L_u, where L_u = Σ_{v ∈ N(u)} (d_v + 1)·P(u before v, v picks u, u not ready in S_v).
6. Let R_u := (d_u + 1)·P(u fails (T0, c)), so that Σ_u R_u = Q(T0, c). It suffices to prove L_u ≤ R_u for every u.

**u-centred coordinates.**
- Let X := V ∖ {u}, N := n − 1, and let τ be a uniform order of X. Insert u at a uniform slot p ∈ {0, …, N}.
- Let F_u = { Y ⊆ X : T0 embeds in G[Y ∪ {u}] with c ↦ u }, which is closed upward. Let h be its hitting time in τ (N + 1 if never).
- u fails iff p < h, so R_u = (d_u + 1)·E[h]/n.
- For v ∈ N(u), let i_v be v's index in τ, and K_v the number of neighbours of v other than u that precede v in τ.
- The event "u before v" has conditional probability i_v/n. Given it, v picks u with probability 1/(K_v + 1). The event "u not ready in S_v" is exactly {i_v ≤ h}.
- So L_u = (1/n)·Σ_{v ∈ N(u)} E[Z_v·1{i_v ≤ h}], where Z_v := i_v·(d_v + 1)/(K_v + 1).
- (Convention: if h = N + 1, every v counts as having i_v ≤ h.)

Therefore L_u ≤ R_u follows from Lemma B (applied to each v ∈ N(u)) and Lemma A (with A = N(u)):
- **(B)** E[Z_v·1{i_v ≤ h}] ≤ n·P(i_v ≤ h).
- **(A)** n·E[ #{v ∈ A : i_v ≤ h} ] ≤ (|A| + 1)·E[h].

### Proof of (A)
1. Insert a "phantom" element ★ uniformly into τ. The stopping rule ignores ★. Then P(★ is revealed by the stop) = E[h]/n, and (A) becomes Σ_{v ∈ A} P(v revealed) ≤ (a + 1)·P(★ revealed), where a = |A|.
2. Condition on the positions of all elements outside A ∪ {★}, on the set of slots s_1 < … < s_{a+1} occupied by A ∪ {★}, and on the order α of A. The rank r of ★ among the slots is then uniform on {1, …, a + 1}.
3. Let R(r) be the number of slots revealed by the stop in configuration r. Configurations r and r + 1 differ by swapping ★ and α_r between s_r and s_{r+1}. Monotonicity of F gives:
   (i) R(r) ≥ R(r + 1);
   (ii) R(r) = R(r + 1) unless R(r + 1) = r, in which case R(r) ∈ {r, r + 1}.
   Proof of (ii). Let T_r and T_{r+1} be the stop times. The prefixes of the two configurations agree before s_r and from s_{r+1} on. In between, configuration r's prefix is contained in configuration r+1's.
   - If T_{r+1} < s_r, the runs agree up to T_{r+1}, so T_r = T_{r+1}.
   - If T_{r+1} ≥ s_{r+1}, configuration r+1 does not stop before s_{r+1}, so neither does configuration r (its prefixes are smaller there). From s_{r+1} on the prefixes agree, so T_r = T_{r+1}.
   - If s_r ≤ T_{r+1} < s_{r+1} (the stop may fall at an element outside A strictly between the slots), then R(r+1) = r. Configuration r's prefix at time s_{r+1} contains configuration r+1's stopping set, so T_r ∈ [T_{r+1}, s_{r+1}] and R(r) ∈ {r, r+1}.
4. ★ is revealed iff R(r) ≥ r, which holds exactly for r ≤ r*.
5. From (i) and (ii): R(r) = r* for r > r*, and R(r) = R(r*) ≤ r* + 1 for r ≤ r*.
6. So Σ_r R(r) ≤ (a + 2)·r*. This is exactly Σ_v P(v revealed) ≤ (a + 1)·P(★ revealed) for this configuration. Average over configurations. ∎

### Proof of (B)
1. Undo the substitution: with u inserted uniformly, (B) is equivalent to (m + 2)·P(E ∧ rev) ≤ P(rev). Here:
   - m = d_v − 1;
   - E = {u before v and v picks u};
   - rev = {i_v ≤ h};
   - u is null for the stopping rule.
2. Condition on the positions of everything outside N[v] = M ∪ {u, v}, where M = N(v) ∖ {u}, and on the slot set s_1 < … < s_{m+2} of N[v]. The arrangement of N[v] in these slots is then uniform: a uniform order ρ of M ∪ {v} (v at rank r′), together with u's slot index ℓ, uniform and independent.
3. If ℓ ≤ r′, then v sits at s_{r′+1}, and E holds with probability 1/r′. If ℓ > r′, then v sits at s_{r′} and E fails. Moreover rev(ℓ) = c is the same for all ℓ > r′. The reason: rev = {i_v ≤ h} holds iff the set of X-elements preceding v is not in F_u (u is null for the stop). For every ℓ > r′, that set is the same: the outside elements before s_{r′} together with the M-elements of ρ-rank < r′, which sit at s_1, …, s_{r′−1}. Where u and the later M-elements land does not affect it.
4. If c = 0, the stop happens before s_{r′} when ℓ > r′. Then for every ℓ ≤ r′ the stop happens by time s_{r′} < s_{r′+1}, since the revealed set at s_{r′} contains the earlier stopping set. So rev(ℓ) = 0 for all ℓ ≤ r′.
5. Let α be the average of rev(ℓ) over ℓ ≤ r′. Then P(E ∧ rev | ρ) = α/(m + 2) and P(rev | ρ) = (r′α + (m + 2 − r′)c)/(m + 2). The required inequality reduces to (m + 2 − r′)·α ≤ (m + 2 − r′)·c.
6. If c = 1 this holds because α ≤ 1; if c = 0, step 4 gives α = 0. ∎

This proves Lemma P, and with it W and the theorem.

---

## Computational checks [Computed]
All exact (rational arithmetic or exhaustive enumeration), no violations anywhere; equality holds on cliques, where every bound in the chain is tight.
- W itself: every rooted tree up to 7 vertices on 1,705 graphs up to 11 vertices plus 28 graphs with 12–13 vertices; all 23 trees on 8 vertices on 12 near-extremal graphs with 10–11 vertices; and, in a separate check, every graph up to 6 vertices against every rooted tree up to 5 vertices (5,796 cases).
- Lemmas G and P separately on the 1,705-graph set; the per-vertex planting inequality for arbitrary monotone stopping rules on 3,938 random cases.
- The per-configuration inequalities inside the proofs of (A) and (B), over every internal arrangement in 6,000 random configurations.
- The referee's independent code: every graph up to 7 vertices with every rooted tree up to 6 vertices, 3,000 random graphs on 8–9 vertices, and every monotone stopping rule on up to 5 elements for (A), (B) and gluing; over 3 million checks, all peaking at exactly zero.

These cover only small sizes, where Erdős–Sós is already known; they test the lemmas, not the theorem's hard range.

## AI use
The argument was found and written with Claude (Anthropic), working from its own reasoning and code with no literature lookup; separate Claude instances acted as adversarial referees. Claude is a tool, not an author.

Author: Logan Eberwein, Independent Researcher, ORCID 0009-0004-5650-9313
