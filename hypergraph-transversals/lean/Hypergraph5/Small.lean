import Hypergraph5.Basic

/-!
# Tools for fixed finite hypergraphs
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- `τ ≥ 2` if no single vertex meets every edge -/
theorem two_le_τ (hV : H.V.Nonempty) (h : ∀ a ∈ H.V, ∃ e ∈ H.E, a ∉ e) : 2 ≤ H.τ := by
  refine le_τ fun T hT => ?_
  by_contra hc
  have : T.card ≤ 1 := by omega
  obtain ⟨a, ha⟩ := hV
  obtain ⟨b, hb, hTb⟩ : ∃ b ∈ H.V, T ⊆ {b} := by
    rcases T.eq_empty_or_nonempty with h0 | ⟨b, hb⟩
    · exact ⟨a, ha, h0 ▸ Finset.empty_subset _⟩
    · exact ⟨b, hT.1 hb, fun x hx => Finset.mem_singleton.2 (Finset.card_le_one.1 this x hx b hb)⟩
  obtain ⟨e, he, hbe⟩ := h b hb
  obtain ⟨x, hx⟩ := hT.2 e he
  rw [Finset.mem_inter] at hx
  exact hbe (Finset.mem_singleton.1 (hTb hx.2) ▸ hx.1)

/-- `τ ≥ 3` if no two vertices meet every edge -/
theorem three_le_τ (hV : H.V.Nonempty) (h : ∀ a ∈ H.V, ∀ b ∈ H.V, ∃ e ∈ H.E, a ∉ e ∧ b ∉ e) :
    3 ≤ H.τ := by
  refine le_τ fun T hT => ?_
  by_contra hc
  obtain ⟨v, hv⟩ := hV
  obtain ⟨a, ha, b, hb, hsub⟩ : ∃ a ∈ H.V, ∃ b ∈ H.V, T ⊆ {a, b} := by
    rcases T.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
    · exact ⟨v, hv, v, hv, h0 ▸ Finset.empty_subset _⟩
    have h1 := Finset.card_erase_add_one ha
    rcases (T.erase a).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
    · refine ⟨a, hT.1 ha, a, hT.1 ha, fun x hx => ?_⟩
      by_cases hxa : x = a
      · simp [hxa]
      · have : x ∈ T.erase a := Finset.mem_erase.2 ⟨hxa, hx⟩
        rw [h0] at this
        exact absurd this (Finset.notMem_empty _)
    refine ⟨a, hT.1 ha, b, hT.1 (Finset.mem_of_mem_erase hb), fun x hx => ?_⟩
    by_cases hxa : x = a
    · simp [hxa]
    have hx' : x ∈ T.erase a := Finset.mem_erase.2 ⟨hxa, hx⟩
    have : x = b := Finset.card_le_one.1 (by omega) x hx' b hb
    simp [this]
  obtain ⟨e, he, hae, hbe⟩ := h a ha b hb
  obtain ⟨x, hx⟩ := hT.2 e he
  rw [Finset.mem_inter] at hx
  have := hsub hx.2
  rw [Finset.mem_insert, Finset.mem_singleton] at this
  rcases this with rfl | rfl
  exacts [hae hx.1, hbe hx.1]

/-- connectivity from one edge meeting all others, when no vertex is isolated -/
theorem connected_of_hub {f : Finset ℕ} (hf : f ∈ H.E) (hmeet : ∀ e ∈ H.E, (e ∩ f).Nonempty)
    (hcov : ∀ v ∈ H.V, ∃ e ∈ H.E, v ∈ e) : H.Connected := by
  obtain ⟨x₀, hx₀⟩ := H.edge_nonempty hf
  refine connected_iff.2 ⟨⟨x₀, H.subset f hf hx₀⟩, fun S hS ⟨s, hs⟩ hcl => ?_⟩
  refine Finset.Subset.antisymm hS fun v hv => ?_
  have hfS : f ⊆ S := by
    obtain ⟨e, he, hse⟩ := hcov s (hS hs)
    have heS := hcl.sub_of_mem he hse hs
    obtain ⟨y, hy⟩ := hmeet e he
    rw [Finset.mem_inter] at hy
    exact hcl.sub_of_mem hf hy.2 (heS hy.1)
  obtain ⟨e, he, hve⟩ := hcov v hv
  obtain ⟨y, hy⟩ := hmeet e he
  rw [Finset.mem_inter] at hy
  exact hcl.sub_of_mem he hy.1 (hfS hy.2) hve

end Hypergraph
