import Hypergraph5.Furedi

/-!
# `6 τ ≤ n + m` from Theorem 9 of the Tuza–Vestergaard paper

Henning and Yeo (SIAM J. Discrete Math. 37 (2023) 1275–1310, Theorem 9; restated as Theorem 9 of
European J. Combin. 130 (2025) 104201): a 6-uniform hypergraph with `Δ ≤ 3` satisfies
`20 τ ≤ 2 n + 6 m + Φ(H)`, where `Φ(H)` is the maximum of `2 |B| + |B₁| + ∑_{C ∈ S} f_H(C)` over
vertex-disjoint families of subhypergraphs. `HY_Thm9` below is that statement, keeping from the
family of bad hypergraphs only the property `n = 2 m + 4` (their Lemma 7(a)). It is the only
unproved hypothesis here.
-/

namespace HypergraphK

open Finset

/-- the number of edges of `H` inside `W` -/
def inside (H : HypergraphK 6) (W : Finset ℕ) : ℕ := (H.E.filter fun e => e ⊆ W).card

/-- `W` spans a component of `H` which has `n = 2 m + 4` -/
def IsBadComp (H : HypergraphK 6) (W : Finset ℕ) : Prop :=
  W ⊆ H.V ∧ (∀ e ∈ H.E, (e ∩ W).Nonempty → e ⊆ W) ∧ W.card = 2 * H.inside W + 4

/-- `W` spans a subhypergraph with `n = 2 m + 4`, met by exactly one further edge, in one vertex -/
def IsBadPendant (H : HypergraphK 6) (W : Finset ℕ) : Prop :=
  W ⊆ H.V ∧ (∃ f ∈ H.E, ¬ f ⊆ W ∧ (f ∩ W).card = 1 ∧
      ∀ e ∈ H.E, (e ∩ W).Nonempty → e ⊆ W ∨ e = f) ∧
    W.card = 2 * H.inside W + 4

/-- the table `f_H(C)` as a function of the number `r` of vertices of `C` of degree 2 in `H` -/
def fSB : ℕ → ℕ
  | 3 => 1 | 4 => 1 | 5 => 1 | 6 => 2 | 7 => 2 | 8 => 3 | 9 => 4 | _ => 0

/-- **Henning–Yeo, Theorem 9** (hypothesis). `B`, `P`, `S` are the vertex sets of the bad
components, of the pendant bad subhypergraphs and of the copies of `SB`. -/
def HY_Thm9 : Prop :=
  ∀ H : HypergraphK 6, H.maxDeg ≤ 3 → ∃ B P S : Finset (Finset ℕ),
    (∀ W ∈ B, H.IsBadComp W) ∧ (∀ W ∈ P, H.IsBadPendant W) ∧
    (∀ W ∈ S, W ⊆ H.V ∧ W.card = 9) ∧
    Disjoint B P ∧ Disjoint (B ∪ P) S ∧ ((B ∪ P ∪ S : Finset _) : Set (Finset ℕ)).PairwiseDisjoint id ∧
    20 * H.τ ≤ 2 * H.V.card + 6 * H.E.card + 2 * B.card + P.card +
      ∑ W ∈ S, fSB (W.filter fun v => H.deg v = 2).card

theorem sum_deg_on (H : HypergraphK 6) (W : Finset ℕ) :
    ∑ v ∈ W, H.deg v = ∑ e ∈ H.E, (e ∩ W).card := by
  unfold deg
  refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
    (s := W) (t := H.E)).trans (sum_congr rfl fun e _ => ?_)
  rw [bipartiteBelow, filter_mem_eq_inter, inter_comm]

theorem sum_inter_inside (H : HypergraphK 6) (W : Finset ℕ) :
    ∑ e ∈ H.E.filter (fun e => e ⊆ W), (e ∩ W).card = 6 * H.inside W := by
  rw [inside, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun e he => ?_
  rw [mem_filter] at he
  rw [inter_eq_left.2 he.2, H.uniform e he.1]

/-- the deficiency `∑ (3 − d(v))` of a vertex set -/
def defic (H : HypergraphK 6) (W : Finset ℕ) : ℕ := ∑ v ∈ W, (3 - H.deg v)

theorem defic_add {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ} (hW : W ⊆ H.V) :
    H.defic W + ∑ v ∈ W, H.deg v = 3 * W.card := by
  rw [defic, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
  refine sum_congr rfl fun v hv => ?_
  have : H.deg v ≤ 3 := (le_sup (f := H.deg) (hW hv)).trans hΔ
  omega

theorem defic_badComp {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ}
    (h : H.IsBadComp W) : H.defic W = 12 := by
  obtain ⟨hW, hc, hn⟩ := h
  have h1 := H.defic_add hΔ hW
  have h2 : ∑ v ∈ W, H.deg v = 6 * H.inside W := by
    rw [sum_deg_on, ← sum_inter_inside]
    refine (sum_subset (filter_subset _ _) fun e he hn => ?_).symm
    rw [card_eq_zero]
    by_contra hne
    exact hn (mem_filter.2 ⟨he, hc e he (nonempty_of_ne_empty hne)⟩)
  omega

theorem defic_badPendant {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ}
    (h : H.IsBadPendant W) : H.defic W = 11 := by
  obtain ⟨hW, ⟨f, hf, hfW, hf1, hc⟩, hn⟩ := h
  have h1 := H.defic_add hΔ hW
  have h2 : ∑ v ∈ W, H.deg v = 6 * H.inside W + 1 := by
    rw [sum_deg_on, ← sum_inter_inside, ← hf1]
    have hnot : f ∉ H.E.filter fun e => e ⊆ W := fun h => hfW (mem_filter.1 h).2
    rw [add_comm, ← sum_insert (f := fun e => (e ∩ W).card) hnot]
    refine (sum_subset (insert_subset hf (filter_subset _ _)) fun e he hn => ?_).symm
    rw [card_eq_zero]
    by_contra hne
    rcases hc e he (nonempty_of_ne_empty hne) with h | rfl
    · exact hn (mem_insert_of_mem (mem_filter.2 ⟨he, h⟩))
    · exact hn (mem_insert_self _ _)
  omega

theorem fSB_bound {H : HypergraphK 6} (hΔ : H.maxDeg ≤ 3) {W : Finset ℕ} (hW : W ⊆ H.V)
    (h9 : W.card = 9) : 9 * fSB (W.filter fun v => H.deg v = 2).card ≤ 4 * H.defic W := by
  have hr : (W.filter fun v => H.deg v = 2).card ≤ H.defic W := by
    rw [card_eq_sum_ones, sum_filter, defic]
    refine sum_le_sum fun v _ => ?_
    split_ifs with h <;> omega
  have h : ∀ r, r ≤ 9 → 9 * fSB r ≤ 4 * r := by
    intro r hr
    interval_cases r <;> simp [fSB]
  have hle : (W.filter fun v : ℕ => H.deg v = 2).card ≤ W.card := card_filter_le W _
  have := h _ (hle.trans h9.le)
  omega

/-- **`6 τ ≤ n + m`** for 6-uniform hypergraphs with `Δ ≤ 3`, from Theorem 9 -/
theorem six_τ_le_of_HY9 (h9 : HY_Thm9) : HY_Thm9_consequence := by
  intro H hΔ
  obtain ⟨B, P, S, hB, hP, hS, hBP, hBPS, hdisj, hb⟩ := h9 H hΔ
  -- the deficiencies of the disjoint pieces add up to at most that of `H`
  have hsubV : ∀ W ∈ B ∪ P ∪ S, W ⊆ H.V := by
    intro W hW
    rcases mem_union.1 hW with h | h
    · rcases mem_union.1 h with h | h
      exacts [(hB W h).1, (hP W h).1]
    · exact (hS W h).1
  have htot : ∑ W ∈ B ∪ P ∪ S, H.defic W ≤ H.defic H.V := by
    have h1 : ∑ v ∈ (B ∪ P ∪ S).biUnion id, (3 - H.deg v) = ∑ W ∈ B ∪ P ∪ S, H.defic W :=
      sum_biUnion hdisj
    rw [← h1]
    exact sum_le_sum_of_subset (biUnion_subset.2 hsubV)
  rw [sum_union hBPS, sum_union hBP] at htot
  have e1 : ∑ W ∈ B, H.defic W = 12 * B.card := by
    rw [sum_congr rfl fun W hW => defic_badComp hΔ (hB W hW), sum_const, smul_eq_mul, mul_comm]
  have e2 : ∑ W ∈ P, H.defic W = 11 * P.card := by
    rw [sum_congr rfl fun W hW => defic_badPendant hΔ (hP W hW), sum_const, smul_eq_mul, mul_comm]
  have e3 : 9 * ∑ W ∈ S, fSB (W.filter fun v => H.deg v = 2).card ≤
      4 * ∑ W ∈ S, H.defic W := by
    rw [mul_sum, mul_sum]
    exact sum_le_sum fun W hW => fSB_bound hΔ (hS W hW).1 (hS W hW).2
  have hV := H.defic_add hΔ (subset_refl H.V)
  have hm : ∑ v ∈ H.V, H.deg v = 6 * H.E.card := by
    rw [sum_deg_on, mul_comm, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun e he => by rw [inter_eq_left.2 (H.subset e he), H.uniform e he]
  omega

/-- `θ₃,₇ ≤ 67/294`, conditional only on Theorem 9 -/
theorem theta37_le_of_HY9 (h9 : HY_Thm9) : sSup ratios37 ≤ 67 / 294 :=
  theta37_le_of_HY (six_τ_le_of_HY9 h9)

end HypergraphK
