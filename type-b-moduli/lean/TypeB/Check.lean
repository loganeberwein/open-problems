import TypeB.Main

/-!
Sanity checks of the definitions against the table of `P_{M^B_{0,n}}` in
Ferroni-Pagaria-Vecchi (after Yuzvinsky), and the real-rootedness statement as in Conjecture 4.13.
-/

namespace TypeB

open Polynomial Finset

theorem A_two : A 2 = 1 := by
  rw [A_succ le_rfl]; simp [A_one]

theorem A_three : A 3 = X + 1 := by
  rw [A_succ (by norm_num : 1 ≤ 2), show Ico 2 (2 + 1) = {2} from rfl]
  simp [A_two, A_one, add_comm]

theorem A_four : A 4 = X ^ 2 + 5 * X + 1 := by
  rw [A_succ (by norm_num : 1 ≤ 3), show Ico 2 (3 + 1) = {2, 3} from rfl]
  simp [A_three, A_two, A_one, show Nat.choose 3 2 = 3 from rfl, map_ofNat]
  ring

theorem table_two : B 2 = X + 1 := by
  rw [B_two]; simp

theorem table_three : B 3 = X ^ 2 + 8 * X + 1 := by
  rw [B_succ, show Icc 1 2 = {1, 2} from rfl, show Icc 2 2 = {2} from rfl]
  simp [table_two, B_one, B_zero, A_two, map_ofNat]
  ring

theorem table_four : B 4 = X ^ 3 + 35 * X ^ 2 + 35 * X + 1 := by
  rw [B_succ, show Icc 1 3 = {1, 2, 3} from rfl, show Icc 2 3 = {2, 3} from rfl]
  simp [table_three, table_two, B_one, B_zero, A_three, A_two,
    show Nat.choose 3 2 = 3 from rfl, map_ofNat]
  ring

theorem table_five : B 5 = X ^ 4 + 122 * X ^ 3 + 482 * X ^ 2 + 122 * X + 1 := by
  rw [B_succ, show Icc 1 4 = {1, 2, 3, 4} from rfl, show Icc 2 4 = {2, 3, 4} from rfl]
  simp [table_four, table_three, table_two, B_one, B_zero, A_four, A_three, A_two,
    show Nat.choose 4 2 = 6 from rfl, show Nat.choose 4 3 = 4 from rfl, map_ofNat]
  ring

/-- Conjecture 4.13 as worded: every `B_n` is real-rooted -/
theorem B_splits (n : ℕ) : (B n).Splits := by
  match n with
  | 0 => rw [B_zero]; exact Splits.one
  | 1 => rw [B_one]; exact Splits.one
  | m + 2 =>
    obtain ⟨τ, -, -, h, -⟩ := conjecture_4_13 (m + 2) (by omega)
    rw [h]
    exact Splits.prod fun i _ => Splits.X_sub_C _

end TypeB

#print axioms TypeB.conjecture_4_13
#print axioms TypeB.B_splits
#print axioms TypeB.table_five
