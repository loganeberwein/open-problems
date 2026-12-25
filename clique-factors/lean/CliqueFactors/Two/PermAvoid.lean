import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi

/-!
# A permutation avoiding two forbidden pairs
-/

namespace CliqueFactors

set_option maxRecDepth 4000 in
theorem perm_avoid_two : ∀ a b : Fin 3 × Fin 3,
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, (i, σ i) ≠ a ∧ (i, σ i) ≠ b := by decide

theorem perm_avoid (E : Finset (Fin 3 × Fin 3)) (hE : E.card ≤ 2) :
    ∃ σ : Equiv.Perm (Fin 3), ∀ i, (i, σ i) ∉ E := by
  obtain ⟨a, b, h⟩ : ∃ a b : Fin 3 × Fin 3, ∀ p ∈ E, p = a ∨ p = b := by
    rcases E.eq_empty_or_nonempty with e | ⟨a, ha⟩
    · exact ⟨(0, 0), (0, 0), by simp [e]⟩
    have h1 : (E.erase a).card ≤ 1 := by
      rw [Finset.card_erase_of_mem ha]; omega
    rcases (E.erase a).eq_empty_or_nonempty with e | ⟨b, hb⟩
    · refine ⟨a, a, fun p hp => Or.inl ?_⟩
      by_contra c
      have : p ∈ E.erase a := Finset.mem_erase.2 ⟨c, hp⟩
      rw [e] at this
      exact Finset.notMem_empty _ this
    · refine ⟨a, b, fun p hp => or_iff_not_imp_left.2 fun c => ?_⟩
      exact Finset.card_le_one.1 h1 p (Finset.mem_erase.2 ⟨c, hp⟩) b hb
  obtain ⟨σ, hσ⟩ := perm_avoid_two a b
  exact ⟨σ, fun i c => (h _ c).elim (hσ i).1 (hσ i).2⟩

end CliqueFactors
