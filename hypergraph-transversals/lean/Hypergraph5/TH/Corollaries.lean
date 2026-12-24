import Hypergraph5.TH.Final
import Hypergraph5.Target12
import Hypergraph5.Target4Sup

/-!
Consequences of the unconditional form of Theorem E for the constants `c₅` and `θ₄,₅`.
-/

namespace Hypergraph

/-- every 4-regular 5-uniform hypergraph satisfies `135 τ ≤ 46 n` -/
theorem fourRegular_fortySix (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    135 * H.τ ≤ 46 * H.V.card := by
  have h1 := sharper_unconditional H fun v hv => (h4 v hv).le
  have h2 : H.n₄ = H.V.card := by
    unfold n₄
    rw [Finset.filter_true_of_mem h4]
  have h3 := H.sum_deg
  rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul] at h3
  omega

/-- the supremum of `τ/n` over 4-regular 5-uniform hypergraphs is at most `46/135` -/
theorem sSup_ratios4_le_fortySix : sSup ratios4 ≤ 46 / 135 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨H, hne, h4, rfl⟩
  have hn : (0 : ℝ) < H.V.card := by exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hn]
  have h : (135 : ℝ) * H.τ ≤ 46 * H.V.card := by exact_mod_cast H.fourRegular_fortySix h4
  linarith

/-- `c₅ ≤ 46/243` -/
theorem c5_upper_fortySix : c5 ≤ 46 / 243 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨H, hne, rfl⟩
  have hn : (0 : ℝ) < H.V.card := by exact_mod_cast hne.card_pos
  have hm : (0 : ℝ) ≤ H.E.card := Nat.cast_nonneg _
  rw [div_le_iff₀ (by linarith)]
  have h : (243 : ℝ) * H.τ ≤ 46 * (H.V.card + H.E.card) := by
    exact_mod_cast H.twoFortyThree_unconditional
  linarith

end Hypergraph
