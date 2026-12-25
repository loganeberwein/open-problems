import Hypergraph5.Target8

/-!
A minimal violator is connected and critical: the first sentence of Section 5 of the paper, which
`section5` establishes inside its proof but does not include in its conclusion.
-/

namespace Hypergraph

theorem section5_connected_critical (H : Hypergraph)
    (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    H.Connected ∧ H.Critical := by
  have IH : ∀ G : Hypergraph, G.V.card + G.E.card < H.V.card + H.E.card → 0 ≤ G.Φ := by
    intro G hG
    by_contra h
    have h' : 3 * (G.V.card + G.E.card) < 16 * G.τ := by
      simp only [Φ] at h; omega
    have := hmin G h'
    omega
  have hneg : H.Φ < 0 := by simp only [Φ]; omega
  -- `H` is connected
  have hcon : H.Connected := by
    have hP := H.isPartition_comps
    rcases Nat.lt_or_ge H.comps.card 2 with h | h
    · unfold Connected
      have : H.comps.card ≠ 0 := by
        intro h0
        rw [Finset.card_eq_zero] at h0
        have := hP.sum_Φ
        rw [h0, Finset.sum_empty] at this
        omega
      omega
    · exfalso
      have : 0 ≤ ∑ C ∈ H.comps, (H.restrict C).Φ := by
        refine Finset.sum_nonneg fun C hC => IH _ ?_
        obtain ⟨D, hD, hne⟩ := Finset.exists_mem_ne (show 1 < H.comps.card by omega) C
        have h1 := Finset.card_le_card
          (Finset.union_subset (hP.part_subset hC) (hP.part_subset hD))
        rw [Finset.card_union_of_disjoint (show Disjoint C D from hP.disj hC hD hne.symm)] at h1
        have h2 := (comp_nonempty hD).card_pos
        have h3 : (H.restrict C).E.card ≤ H.E.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        show C.card + (H.restrict C).E.card < H.V.card + H.E.card
        omega
      rw [hP.sum_Φ] at this
      omega
  -- `H` is critical
  have hcrit : H.Critical := by
    intro e he
    refine lt_of_le_of_ne (τ_delE_le _) fun heq => ?_
    have h1 : (H.delE e).E.card + 1 = H.E.card := Finset.card_erase_add_one he
    have h2 := IH (H.delE e) (by change H.V.card + _ < _; omega)
    change 0 ≤ 3 * ((H.V.card : ℤ) + (H.delE e).E.card) - 16 * (H.delE e).τ at h2
    simp only [Φ] at hneg
    omega
  exact ⟨hcon, hcrit⟩

end Hypergraph
