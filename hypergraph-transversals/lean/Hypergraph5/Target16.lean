import Hypergraph5.UniformCritical

/-!
# Target 16 (Theorem R): the reduction for `k`-uniform hypergraphs with `Δ ≤ 3`
-/

namespace HypergraphK

variable {k : ℕ} [NeZero k] {H : HypergraphK k}

/-- `Ψ = 6n + m − 2(2k+1)τ` -/
def Ψ (H : HypergraphK k) : ℤ := 6 * H.V.card + H.E.card - 2 * (2 * k + 1) * H.τ

omit [NeZero k] in
/-- `Σ d(x) = k m` -/
theorem sum_deg (H : HypergraphK k) : ∑ x ∈ H.V, H.deg x = k * H.E.card := by
  simp only [deg, Finset.card_filter]
  rw [Finset.sum_comm, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (H.subset e he),
    H.uniform e he]

theorem IsPartition.sum_Ψ {P : Finset (Finset ℕ)} (hP : H.IsPartition P) :
    ∑ C ∈ P, (H.restrict C).Ψ = H.Ψ := by
  unfold Ψ
  simp only [restrict_V]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, hP.sum_card_V, hP.sum_card_E, hP.sum_τ]

/-- the reduction to a connected critical sub-hypergraph without isolated vertices -/
theorem exists_reduced (H : HypergraphK k) (hΔ : ∀ v ∈ H.V, H.deg v ≤ 3) (hΨ : H.Ψ < 0) :
    ∃ K : HypergraphK k, K.V ⊆ H.V ∧ K.E ⊆ H.E ∧ (∀ v ∈ K.V, K.deg v ≤ 3) ∧ K.Connected ∧
      K.Critical ∧ (∀ v ∈ K.V, 0 < K.deg v) ∧ K.Ψ < 0 := by
  induction hs : H.V.card + H.E.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    -- it suffices to find a smaller sub-hypergraph with `Ψ < 0`
    have reduce : ∀ G : HypergraphK k, G.V ⊆ H.V → G.E ⊆ H.E → G.Ψ < 0 →
        G.V.card + G.E.card < H.V.card + H.E.card →
        ∃ K : HypergraphK k, K.V ⊆ H.V ∧ K.E ⊆ H.E ∧ (∀ v ∈ K.V, K.deg v ≤ 3) ∧ K.Connected ∧
          K.Critical ∧ (∀ v ∈ K.V, 0 < K.deg v) ∧ K.Ψ < 0 := by
      intro G hV hE hG hlt
      have hdeg : ∀ v ∈ G.V, G.deg v ≤ 3 := fun v hv =>
        (Finset.card_le_card (Finset.filter_subset_filter _ hE)).trans (hΔ v (hV hv))
      obtain ⟨K, h1, h2, h3⟩ := ih _ hlt G hdeg hG rfl
      exact ⟨K, h1.trans hV, h2.trans hE, h3⟩
    by_cases hcrit : H.Critical
    swap
    · -- delete an edge that does not change `τ`
      unfold Critical at hcrit
      push Not at hcrit
      obtain ⟨e, he, hτ⟩ := hcrit
      have heq : (H.delE e).τ = H.τ := le_antisymm (τ_delE_le e) hτ
      have hc := Finset.card_erase_add_one he
      refine reduce (H.delE e) (Finset.Subset.refl _) (Finset.erase_subset _ _) ?_ ?_
      · unfold Ψ at hΨ ⊢
        rw [heq]
        change 6 * (H.V.card : ℤ) + ((H.E.erase e).card : ℤ) - 2 * (2 * k + 1) * H.τ < 0
        omega
      · change H.V.card + (H.E.erase e).card < _
        omega
    by_cases hiso : ∃ v ∈ H.V, H.deg v = 0
    · -- delete an isolated vertex
      obtain ⟨v, hv, hd⟩ := hiso
      have hno : ∀ e ∈ H.E, v ∉ e := by
        intro e he hve
        have : e ∈ H.E.filter (fun e => v ∈ e) := Finset.mem_filter.2 ⟨he, hve⟩
        rw [Finset.card_eq_zero.1 hd] at this
        exact Finset.notMem_empty _ this
      have hE : (H.delV v).E = H.E := Finset.filter_true_of_mem hno
      have hVc : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have hτ : (H.delV v).τ = H.τ := by
        refine le_antisymm ?_ ?_
        · obtain ⟨T, hT, hc⟩ := H.exists_minT
          have h : (H.delV v).IsTransversal (T.erase v) := by
            refine ⟨Finset.erase_subset_erase v hT.1, fun e he => ?_⟩
            rw [hE] at he
            obtain ⟨x, hx⟩ := hT.2 e he
            obtain ⟨hxe, hxT⟩ := Finset.mem_inter.1 hx
            exact ⟨x, Finset.mem_inter.2 ⟨hxe, Finset.mem_erase.2
              ⟨fun h => hno e he (h ▸ hxe), hxT⟩⟩⟩
          exact hc ▸ (τ_le h).trans (Finset.card_erase_le)
        · obtain ⟨T, hT, hc⟩ := (H.delV v).exists_minT
          refine hc ▸ τ_le ⟨hT.1.trans (Finset.erase_subset _ _), fun e he => ?_⟩
          exact hT.2 e (by rw [hE]; exact he)
      refine reduce (H.delV v) (Finset.erase_subset _ _) (Finset.filter_subset _ _) ?_ ?_
      · unfold Ψ at hΨ ⊢
        rw [hτ, hE]
        omega
      · rw [hE]
        omega
    by_cases hcon : H.Connected
    · refine ⟨H, Finset.Subset.refl _, Finset.Subset.refl _, hΔ, hcon, hcrit, fun v hv => ?_, hΨ⟩
      exact Nat.pos_of_ne_zero fun h => hiso ⟨v, hv, h⟩
    -- some component has `Ψ < 0`
    have hP := H.isPartition_comps
    obtain ⟨C, hC, hCΨ⟩ : ∃ C ∈ H.comps, (H.restrict C).Ψ < 0 := by
      by_contra h
      push Not at h
      have := Finset.sum_nonneg h
      rw [hP.sum_Ψ] at this
      omega
    have htwo : 1 < H.comps.card := by
      have h0 : 0 < H.comps.card := Finset.card_pos.2 ⟨C, hC⟩
      unfold Connected at hcon
      omega
    obtain ⟨D, hD, hne⟩ := Finset.exists_mem_ne htwo C
    have hsub : (H.restrict C).E ⊆ H.E := Finset.filter_subset _ _
    refine reduce (H.restrict C) (comp_subset hC) hsub hCΨ ?_
    have h1 : (C ∪ D).card ≤ H.V.card :=
      Finset.card_le_card (Finset.union_subset (comp_subset hC) (comp_subset hD))
    rw [Finset.card_union_of_disjoint (show Disjoint C D from hP.disj hC hD hne.symm)] at h1
    have h2 := (comp_nonempty hD).card_pos
    have h3 := Finset.card_le_card hsub
    rw [restrict_V]
    omega

/-- **Theorem R.** A `k`-uniform hypergraph with `Δ ≤ 3` and `2(2k+1)τ > 6n + m` contains a
connected critical sub-hypergraph without isolated vertices with `m' + 1 = 2τ'` and
`3n' − k m' ≤ k`. -/
theorem theoremR (k : ℕ) (hk : 0 < k) (H : HypergraphK k) (hΔ : ∀ v ∈ H.V, H.deg v ≤ 3)
    (hviol : 6 * H.V.card + H.E.card < 2 * (2 * k + 1) * H.τ) :
    ∃ K : HypergraphK k, K.V ⊆ H.V ∧ K.E ⊆ H.E ∧ K.Connected ∧ K.Critical ∧
      (∀ v ∈ K.V, 0 < K.deg v) ∧ K.E.card + 1 = 2 * K.τ ∧
      3 * (K.V.card : ℤ) - k * K.E.card ≤ k := by
  haveI : NeZero k := ⟨by omega⟩
  have hΨ : H.Ψ < 0 := by
    unfold Ψ
    have : (6 * (H.V.card : ℤ) + H.E.card) < 2 * (2 * k + 1) * H.τ := by exact_mod_cast hviol
    omega
  obtain ⟨K, hV, hE, hd, hcon, hcrit, hiso, hKΨ⟩ := exists_reduced H hΔ hΨ
  refine ⟨K, hV, hE, hcon, hcrit, hiso, ?_⟩
  have hD : k * K.E.card ≤ 3 * K.V.card := by
    rw [← sum_deg, mul_comm 3, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum hd
  have hC := lemmaC K hcon hcrit
  have hD' : (k : ℤ) * K.E.card ≤ 3 * K.V.card := by exact_mod_cast hD
  have hC' : 2 * (K.τ : ℤ) ≤ K.E.card + 1 := by exact_mod_cast hC
  have hid : K.Ψ = 2 * (3 * (K.V.card : ℤ) - k * K.E.card)
      + (2 * k + 1) * ((K.E.card : ℤ) - 2 * K.τ) := by
    unfold Ψ; ring
  have hm : (K.E.card : ℤ) - 2 * K.τ = -1 := by
    have : (K.E.card : ℤ) - 2 * K.τ < 0 := by
      by_contra h
      push Not at h
      have := mul_nonneg (show (0 : ℤ) ≤ 2 * k + 1 by positivity) h
      omega
    omega
  refine ⟨by omega, ?_⟩
  rw [hm] at hid
  omega

end HypergraphK
