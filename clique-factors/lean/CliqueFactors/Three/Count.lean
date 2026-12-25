import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Three deficient vertices: the two counting lemmas

Section 1.5 of `notes/T3-ALL-M-PROOF.md`. The statements are about an arbitrary relation between two
finite sets, with no graph. `R z y` means that `z` is a neighbour of `y`.
-/

namespace CliqueFactors.Three

open Finset

variable {β γ : Type*} (R : γ → β → Prop) [DecidableRel R]

/-- **Half count.** If every `y ∈ B` has a neighbour in the class `V`, then the values
`N(z) + |S_z|` add up to at least `2|B|`, where `S_z` is the set of vertices for which `z` is the
only neighbour in `V`. -/
theorem half_count [DecidableEq γ] (B : Finset β) (V : Finset γ) (h : ∀ y ∈ B, ∃ z ∈ V, R z y) :
    2 * B.card ≤ ∑ z ∈ V, ((B.filter fun y => R z y).card +
      (B.filter fun y => (V.filter fun v => R v y) = {z}).card) := by
  have h1 : ∑ z ∈ V, (B.filter fun y => R z y).card = ∑ y ∈ B, (V.filter fun z => R z y).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
  have h2 : ∑ z ∈ V, (B.filter fun y => (V.filter fun v => R v y) = {z}).card =
      ∑ y ∈ B, (V.filter fun z => (V.filter fun v => R v y) = {z}).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
      fun z y => (V.filter fun v => R v y) = {z}
  rw [sum_add_distrib, h1, h2, ← sum_add_distrib]
  have two : 2 * B.card = ∑ _y ∈ B, 2 := by simp [mul_comm]
  rw [two]
  refine sum_le_sum fun y hy => ?_
  obtain ⟨z, hz, hzy⟩ := h y hy
  have hpos : 0 < (V.filter fun z => R z y).card := card_pos.2 ⟨z, mem_filter.2 ⟨hz, hzy⟩⟩
  rcases (Nat.one_le_iff_ne_zero.2 hpos.ne').eq_or_lt with h1 | h1
  · obtain ⟨w, hw⟩ := card_eq_one.1 h1.symm
    have hwV : w ∈ V := (mem_filter.1 (hw ▸ mem_singleton_self w)).1
    have : 0 < (V.filter fun z => (V.filter fun v => R v y) = {z}).card :=
      card_pos.2 ⟨w, mem_filter.2 ⟨hwV, hw⟩⟩
    omega
  · omega

/-- **Clique count.** `R z y` is the chosen set of pairs, `e y` the degree of `y` among the vertices
counted. Each set `G_z = {y : R z y}` has at most `e y + 1` elements when it contains `y`, and each
`y` is in at least `t - b + 1 + e y` pairs. Then `t |Y| ≤ b · #{z : G_z ≠ ∅}`. -/
theorem clique_count (Y : Finset β) (Z : Finset γ) (e : β → ℕ) (b t : ℕ) (hbt : b ≤ t)
    (he : ∀ y ∈ Y, e y + 1 ≤ b)
    (hcl : ∀ z ∈ Z, ∀ y ∈ Y, R z y → (Y.filter fun w => R z w).card ≤ e y + 1)
    (hdeg : ∀ y ∈ Y, t + 1 + e y ≤ (Z.filter fun z => R z y).card + b) :
    t * Y.card ≤ b * (Z.filter fun z => ∃ y ∈ Y, R z y).card := by
  let g : γ → ℚ := fun z => ((Y.filter fun w => R z w).card : ℚ)
  have hg : ∀ z ∈ Z, ∀ y ∈ Y, R z y → 0 < g z := fun z _ y hy h =>
    Nat.cast_pos.2 (card_pos.2 ⟨y, mem_filter.2 ⟨hy, h⟩⟩)
  have low : ∀ y ∈ Y, (t : ℚ) ≤ ∑ z ∈ Z.filter (fun z => R z y), (b : ℚ) / g z := by
    intro y hy
    have hC : (0 : ℚ) < (e y : ℚ) + 1 := by positivity
    have hCb : (e y : ℚ) + 1 ≤ b := by exact_mod_cast he y hy
    have htb : (b : ℚ) ≤ t := by exact_mod_cast hbt
    have hd : (t : ℚ) + 1 + e y ≤ (Z.filter fun z => R z y).card + b := by
      exact_mod_cast hdeg y hy
    have each : ∀ z ∈ Z.filter (fun z => R z y), (b : ℚ) / ((e y : ℚ) + 1) ≤ b / g z := by
      intro z hz
      obtain ⟨hzZ, hzy⟩ := mem_filter.1 hz
      refine div_le_div_of_nonneg_left (by positivity) (hg z hzZ y hy hzy) ?_
      show ((Y.filter fun w => R z w).card : ℚ) ≤ (e y : ℚ) + 1
      exact_mod_cast hcl z hzZ y hy hzy
    refine le_trans ?_ (card_nsmul_le_sum _ _ _ each)
    rw [nsmul_eq_mul, mul_div_assoc', le_div_iff₀ hC]
    nlinarith [mul_nonneg (sub_nonneg.2 htb) (sub_nonneg.2 hCb),
      mul_le_mul_of_nonneg_right hd (show (0 : ℚ) ≤ b by positivity)]
  have swap : ∑ y ∈ Y, ∑ z ∈ Z.filter (fun z => R z y), (b : ℚ) / g z =
      ∑ z ∈ Z, ∑ _y ∈ Y.filter (fun y => R z y), (b : ℚ) / g z :=
    (sum_comm' (by intro z y; simp only [mem_filter]; tauto)).symm
  have inner : ∀ z ∈ Z, ∑ _y ∈ Y.filter (fun y => R z y), (b : ℚ) / g z =
      if ∃ y ∈ Y, R z y then (b : ℚ) else 0 := by
    intro z hz
    rw [sum_const, nsmul_eq_mul]
    split_ifs with h
    · obtain ⟨y, hy, hzy⟩ := h
      exact mul_div_cancel₀ _ (hg z hz y hy hzy).ne'
    · rw [filter_eq_empty_iff.2 fun y hy hzy => h ⟨y, hy, hzy⟩]
      simp
  have key : (t : ℚ) * Y.card ≤ b * (Z.filter fun z => ∃ y ∈ Y, R z y).card := by
    calc (t : ℚ) * Y.card = ∑ _y ∈ Y, (t : ℚ) := by rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ y ∈ Y, ∑ z ∈ Z.filter (fun z => R z y), (b : ℚ) / g z := sum_le_sum low
      _ = ∑ z ∈ Z, if ∃ y ∈ Y, R z y then (b : ℚ) else 0 := by rw [swap, sum_congr rfl inner]
      _ = b * (Z.filter fun z => ∃ y ∈ Y, R z y).card := by
          rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  exact_mod_cast key

end CliqueFactors.Three
