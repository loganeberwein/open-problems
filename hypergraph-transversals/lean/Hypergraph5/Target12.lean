import Hypergraph5.Target11
import Hypergraph5.Target2

/-!
# Target 12: the Erdős–Tuza constant, `3/16 ≤ c₅ ≤ 491/2592`
-/

namespace Hypergraph

/-- every 5-uniform hypergraph satisfies `2592 τ ≤ 491 (n + m)` -/
theorem tuza_upper (H : Hypergraph) : 2592 * H.τ ≤ 491 * (H.V.card + H.E.card) := by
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
      have h4 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 4 :=
        Finset.sum_le_sum fun v hv => by have := h5 v hv; omega
      rw [sum_deg, Finset.sum_const, smul_eq_mul] at h4
      have := theoremD H
      omega

/-- the block `F` has `τ = 3` and `n + m = 16` -/
theorem tuza_lower_block : F.τ = 3 ∧ F.V.card + F.E.card = 16 := by
  refine ⟨F_τ, ?_⟩
  rw [F_card_V, F_card_E]

/-- the values `τ/(n+m)` of nonempty 5-uniform hypergraphs -/
def ratios5 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ r = (H.τ : ℝ) / (H.V.card + H.E.card)}

/-- the Erdős–Tuza constant `c₅` -/
noncomputable def c5 : ℝ := sSup ratios5

theorem ratios5_le : ∀ r ∈ ratios5, r ≤ 491 / 2592 := by
  rintro r ⟨H, hne, rfl⟩
  have hn : (0 : ℝ) < H.V.card := by exact_mod_cast hne.card_pos
  have hm : (0 : ℝ) ≤ H.E.card := Nat.cast_nonneg _
  rw [div_le_iff₀ (by linarith)]
  have h : (2592 : ℝ) * H.τ ≤ 491 * (H.V.card + H.E.card) := by exact_mod_cast H.tuza_upper
  linarith

/-- `3/16 ≤ c₅` -/
theorem c5_lower : 3 / 16 ≤ c5 := by
  refine le_csSup ⟨_, ratios5_le⟩ ⟨F, by decide, ?_⟩
  rw [F_τ, F_card_V, F_card_E]
  norm_num

/-- `c₅ ≤ 491/2592` -/
theorem c5_upper : c5 ≤ 491 / 2592 := Real.sSup_le ratios5_le (by norm_num)

end Hypergraph
