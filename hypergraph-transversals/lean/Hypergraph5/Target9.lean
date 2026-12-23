import Hypergraph5.Small

/-!
# Target 9: the explicit critical example on 10 vertices and 7 edges
-/

namespace Hypergraph

def X9 : Hypergraph where
  V := Finset.range 10
  E := {{0,1,2,6,7}, {0,2,4,8,9}, {3,5,6,8,9}, {1,2,3,5,7}, {0,2,4,5,6}, {1,3,4,5,7},
        {4,6,7,8,9}}
  subset := by decide
  uniform := by decide

theorem X9_τ : X9.τ = 3 := by
  refine le_antisymm ?_ (three_le_τ (by decide) (by decide))
  have h : ∃ a ∈ X9.V, ∃ b ∈ X9.V, ∃ c ∈ X9.V,
      X9.IsTransversal {a, b, c} ∧ ({a, b, c} : Finset ℕ).card = 3 := by decide
  obtain ⟨a, _, b, _, c, _, h, hc⟩ := h
  exact hc ▸ τ_le h

theorem X9_critical : X9.Critical := by
  intro e he
  have key : ∀ e ∈ X9.E, ∃ a ∈ X9.V, ∃ b ∈ X9.V,
      (X9.delE e).IsTransversal {a, b} ∧ ({a, b} : Finset ℕ).card ≤ 2 := by decide
  obtain ⟨a, _, b, _, h, hc⟩ := key e he
  have := τ_le h
  rw [X9_τ]
  omega

theorem X9_maxDeg : X9.maxDeg = 4 := by decide

theorem X9_deg_four : X9.deg 4 = 4 := by decide

theorem X9_delV_connected : (X9.delV 4).Connected :=
  connected_of_hub (f := {0,1,2,6,7}) (by decide) (by decide) (by decide)

theorem X9_delV_τ : (X9.delV 4).τ = 2 := by
  refine le_antisymm ?_ (two_le_τ (by decide) (by decide))
  have h : ∃ a ∈ (X9.delV 4).V, ∃ b ∈ (X9.delV 4).V,
      (X9.delV 4).IsTransversal {a, b} ∧ ({a, b} : Finset ℕ).card = 2 := by decide
  obtain ⟨a, _, b, _, h, hc⟩ := h
  exact hc ▸ τ_le h

theorem X9_delV_critical : (X9.delV 4).Critical := by
  intro e he
  have key : ∀ e ∈ (X9.delV 4).E, ∃ a ∈ (X9.delV 4).V,
      ((X9.delV 4).delE e).IsTransversal {a} := by decide
  obtain ⟨a, _, h⟩ := key e he
  have := τ_le h
  rw [Finset.card_singleton] at this
  rw [X9_delV_τ]
  omega

end Hypergraph
