import Hypergraph5.Target3

/-!
# Target 10 (Theorem C): `306 τ ≤ 51 n + 68 m − n₄` for maximum degree at most 4
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- the number of vertices of degree 4 -/
def n4 (H : Hypergraph) : ℕ := (H.V.filter (fun v => H.deg v = 4)).card

theorem deg_delV_le (v w : ℕ) : (H.delV v).deg w ≤ H.deg w :=
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))

theorem deg_delV_of_notMem_star {v w : ℕ} (hw : w ∉ H.star v) : (H.delV v).deg w = H.deg w := by
  unfold deg
  congr 1
  ext e
  simp only [delV, Finset.mem_filter]
  refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, fun hve => hw ?_⟩, h.2⟩⟩
  exact Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨h.1, hve⟩, h.2⟩

/-- **Theorem C**, with the subtraction moved to the left -/
theorem theoremC_add (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    306 * H.τ + H.n4 ≤ 51 * H.V.card + 68 * H.E.card := by
  induction hs : H.V.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    by_cases h : ∃ v ∈ H.V, H.deg v = 4
    · obtain ⟨v, hv, hd⟩ := h
      have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have hE := H.card_delV_E v
      have hτ := τ_le_delV hv
      have hIH := ih (H.delV v).V.card (by omega) (H.delV v)
        (fun w hw => (deg_delV_le v w).trans (h4 w (Finset.mem_of_mem_erase hw))) rfl
      have hn : H.n4 ≤ (H.delV v).n4 + 17 := by
        have hsub : H.V.filter (fun w => H.deg w = 4)
            ⊆ (H.delV v).V.filter (fun w => (H.delV v).deg w = 4) ∪ insert v (H.star v) := by
          intro w hw
          obtain ⟨hwV, hwd⟩ := Finset.mem_filter.1 hw
          rw [Finset.mem_union]
          by_cases hws : w ∈ insert v (H.star v)
          · exact Or.inr hws
          rw [Finset.mem_insert, not_or] at hws
          refine Or.inl (Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hws.1, hwV⟩, ?_⟩)
          rw [deg_delV_of_notMem_star hws.2, hwd]
        have hvs : v ∈ H.star v := by
          obtain ⟨e, he⟩ : (H.E.filter (fun e => v ∈ e)).Nonempty := by
            rw [← Finset.card_pos]; change 0 < H.deg v; omega
          exact Finset.mem_biUnion.2 ⟨e, he, (Finset.mem_filter.1 he).2⟩
        have h17 := H.card_star_le v
        rw [hd] at h17
        rw [Finset.insert_eq_of_mem hvs] at hsub
        have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
        unfold n4
        omega
      omega
    · have h3 : ∀ v ∈ H.V, H.deg v ≤ 3 := fun v hv => by
        have h1 := h4 v hv
        have h2 : H.deg v ≠ 4 := fun hd => h ⟨v, hv, hd⟩
        omega
      have h0 : H.n4 = 0 := by
        unfold n4
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun v hv hd => h ⟨v, hv, hd⟩
      have := H.theorem1
      omega

/-- **Theorem C.** If `Δ(H) ≤ 4` then `306 τ ≤ 51 n + 68 m − n₄`. -/
theorem theoremC (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    306 * H.τ ≤ 51 * H.V.card + 68 * H.E.card - H.n4 := by
  have := theoremC_add H h4
  omega

/-- counting degrees: `5 m ≤ 3 n + n₄` when `Δ ≤ 4` -/
theorem five_m_le (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) : 5 * H.E.card ≤ 3 * H.V.card + H.n4 := by
  have h : ∑ v ∈ H.V, H.deg v ≤ ∑ v ∈ H.V, (3 + if H.deg v = 4 then 1 else 0) := by
    refine Finset.sum_le_sum fun v hv => ?_
    have := h4 v hv
    split_ifs <;> omega
  rw [sum_deg, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
    ← Finset.card_filter, mul_comm H.V.card] at h
  exact h

/-- **Corollary.** Every 5-uniform hypergraph satisfies `34 τ ≤ 6 n + 7 m`. -/
theorem corollaryC (H : Hypergraph) : 34 * H.τ ≤ 6 * H.V.card + 7 * H.E.card := by
  induction hs : H.V.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    by_cases h5 : ∃ v ∈ H.V, 5 ≤ H.deg v
    · obtain ⟨v, hv, hd⟩ := h5
      have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have hE := H.card_delV_E v
      have hτ := τ_le_delV hv
      have hIH := ih (H.delV v).V.card (by omega) (H.delV v) rfl
      omega
    · push Not at h5
      have h4 : ∀ v ∈ H.V, H.deg v ≤ 4 := fun v hv => by have := h5 v hv; omega
      have h1 := theoremC_add H h4
      have h2 := five_m_le h4
      omega

end Hypergraph
