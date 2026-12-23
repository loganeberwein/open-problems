import Hypergraph5.Target3

/-!
# Target 5: Theorem 3, `2592 τ ≤ 491 (n + m) + 9` for connected hypergraphs
-/

namespace Hypergraph

/-- **Theorem 3.** Every connected 5-uniform hypergraph satisfies `2592 τ ≤ 491 (n + m) + 9`. -/
theorem theorem3 (H : Hypergraph) (hcon : H.Connected) :
    2592 * H.τ ≤ 491 * (H.V.card + H.E.card) + 9 := by
  induction hs : H.V.card + H.E.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    by_cases h5 : ∃ v ∈ H.V, 5 ≤ H.deg v
    · obtain ⟨v, hv, hd⟩ := h5
      have hP := (H.delV v).isPartition_comps
      have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have hE := H.card_delV_E v
      have hIH : ∀ C ∈ (H.delV v).comps, 2592 * ((H.delV v).restrict C).τ
          ≤ 491 * (C.card + ((H.delV v).restrict C).E.card) + 9 := by
        intro C hC
        refine ih _ ?_ _ (connected_restrict hC) rfl
        have h1 := Finset.card_le_card (comp_subset hC)
        have h2 : ((H.delV v).restrict C).E.card ≤ (H.delV v).E.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        show C.card + ((H.delV v).restrict C).E.card < H.V.card + H.E.card
        omega
      have hsum := Finset.sum_le_sum hIH
      rw [← Finset.mul_sum, hP.sum_τ, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_add_distrib, hP.sum_card_V, hP.sum_card_E, Finset.sum_const,
        smul_eq_mul] at hsum
      have hp := card_comps_delV_le hcon hv
      have hτ := τ_le_delV hv
      omega
    · push Not at h5
      have h4 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 4 :=
        Finset.sum_le_sum fun v hv => by have := h5 v hv; omega
      rw [sum_deg, Finset.sum_const, smul_eq_mul] at h4
      have := theorem2 H hcon
      omega

end Hypergraph
