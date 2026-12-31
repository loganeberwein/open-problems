import SquareCover.Sound.LeafCore

/-! The chords of the checker for tilts `≥ 1/16`: recursion as a sum, rounding, ranges. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

theorem ceil_mul_ge (a : ℕ) {b : ℕ} (hb : 0 < b) : a ≤ Lines.ceil a b * b := by
  have h1 := Nat.div_add_mod (a + (b - 1)) b
  have h2 := Nat.mod_lt (a + (b - 1)) hb
  rw [Lines.ceil, mul_comm]; omega

theorem ceil_mul_lt (a : ℕ) {b : ℕ} (hb : 0 < b) : Lines.ceil a b * b < a + b := by
  have h1 := Nat.div_mul_le_self (a + (b - 1)) b
  rw [Lines.ceil]; omega

/-- Lower and upper end of the chord on line `j + 1` (offset `2^26`). -/
def lo2 (P R Dn hu hv x j : ℕ) : ℕ :=
  max ((67108864 * R + P * (x + 16777216) - (P * ((j + 1) * 4194304) + hu * Dn)) / R)
    ((67108864 * P + R * ((j + 1) * 4194304) - (R * (x + 16777216) + hv * Dn)) / P)
def hi2 (P R Dn hu hv x j : ℕ) : ℕ :=
  min (Lines.ceil (67108864 * R + hu * Dn + P * (x + 16777216) - P * ((j + 1) * 4194304)) R)
    (Lines.ceil (67108864 * P + R * ((j + 1) * 4194304) + hv * Dn - R * (x + 16777216)) P)

/-- The recursion `chords` is a sum. -/
theorem chords_eq (C W mi mj P R Dn hu hv x y : ℕ) (i : ℕ) : ∀ (pos neg : ℕ) (k : ℕ → ℕ → Bool),
    Lines.chords C W mi mj P R Dn hu hv x y i pos neg k =
      k (pos + ∑ j ∈ Finset.range i, if Nat.ble (hi2 P R Dn hu hv x j) (lo2 P R Dn hu hv x j) then 0 else
          Lines.below C W mi mj (j + 1) (y + hi2 P R Dn hu hv x j))
        (neg + ∑ j ∈ Finset.range i, if Nat.ble (hi2 P R Dn hu hv x j) (lo2 P R Dn hu hv x j) then 0 else
          Lines.below C W mi mj (j + 1) (y + lo2 P R Dn hu hv x j)) := by
  induction i with
  | zero => intro pos neg k; simp [Lines.chords]
  | succ i ih =>
    intro pos neg k
    rw [Lines.chords]
    simp only [force_eq]
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have e1 := (lo2.eq_1 P R Dn hu hv x i).symm
    have e2 := (hi2.eq_1 P R Dn hu hv x i).symm
    rw [e1, e2]
    generalize lo2 P R Dn hu hv x i = l
    generalize hi2 P R Dn hu hv x i = h
    cases hb : Nat.ble h l
    · simp only [ih, Bool.false_eq_true, ite_false]
      rw [add_assoc, add_assoc, add_comm (Lines.below _ _ _ _ _ (y + h)), add_comm (Lines.below _ _ _ _ _ (y + l))]
    · simp only [ih, ite_true, add_zero]

section chord
variable {P R D hu hv x j : ℕ} (hP : 0 < P) (hR : 0 < R) (hD : 0 < D) (hPR : (P : ℝ) ^ 2 + (R : ℝ) ^ 2 = (D : ℝ) ^ 2)
  (hH : (R : ℝ) * hu + P * hv ≤ 14100000 * D)
include hP hR hD hPR hH

theorem w_bound {d w : ℝ} (h1 : |P * d + R * w| < hu * D) (h2 : |-R * d + P * w| < hv * D) : |w| < 14100000 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  rw [abs_lt] at h1 h2 ⊢
  have e : w * D ^ 2 = R * (P * d + R * w) + P * (-R * d + P * w) := by rw [← hPR]; ring
  have k : ((R : ℝ) * hu + P * hv) * D ≤ 14100000 * D ^ 2 := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hH hD'.le
  have a1 := mul_lt_mul_of_pos_left h1.1 hR'
  have a2 := mul_lt_mul_of_pos_left h1.2 hR'
  have b1 := mul_lt_mul_of_pos_left h2.1 hP'
  have b2 := mul_lt_mul_of_pos_left h2.2 hP'
  have hD2 : (0 : ℝ) < D ^ 2 := by positivity
  constructor
  · refine lt_of_mul_lt_mul_right ?_ hD2.le
    rw [e]; nlinarith
  · refine lt_of_mul_lt_mul_right ?_ hD2.le
    rw [e]; nlinarith

/-- A point of the rectangle on line `j + 1` lies strictly between the two ends. -/
theorem chord_mem {w : ℝ} (h1 : |P * ((j + 1 : ℝ) * 4194304 - 16777216 - x) + R * w| < hu * D)
    (h2 : |-R * ((j + 1 : ℝ) * 4194304 - 16777216 - x) + P * w| < hv * D) :
    (lo2 P R D hu hv x j : ℝ) < w + 67108864 ∧ w + 67108864 < hi2 P R D hu hv x j := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hw := abs_lt.1 (w_bound hP hR hD hPR hH h1 h2)
  rw [abs_lt] at h1 h2
  have fl : ∀ A B Q : ℕ, 0 < Q → ((A : ℝ) - B) < (w + 67108864) * Q → (((A - B) / Q : ℕ) : ℝ) < w + 67108864 := by
    intro A B Q hQ h
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    refine lt_of_le_of_lt Nat.cast_div_le ?_
    rw [div_lt_iff₀ hQ']
    rcases le_total B A with c | c
    · rw [Nat.cast_sub c]; exact h
    · rw [Nat.sub_eq_zero_of_le c, Nat.cast_zero]; exact mul_pos (by linarith) hQ'
  have cl : ∀ A B Q : ℕ, 0 < Q → (w + 67108864) * Q < (A : ℝ) - B → w + 67108864 < (Lines.ceil (A - B) Q : ℕ) := by
    intro A B Q hQ h
    have hQ' : (0 : ℝ) < Q := by exact_mod_cast hQ
    refine lt_of_mul_lt_mul_right (h.trans_le ?_) hQ'.le
    have a : A ≤ (A - B) + B := by omega
    have b := ceil_mul_ge (A - B) hQ
    have : A ≤ Lines.ceil (A - B) Q * Q + B := by omega
    have : (A : ℝ) ≤ Lines.ceil (A - B) Q * Q + B := by exact_mod_cast this
    linarith
  constructor
  · rw [lo2, Nat.cast_max]
    refine max_lt (fl _ _ _ hR ?_) (fl _ _ _ hP ?_) <;> push_cast <;> nlinarith
  · rw [hi2, Nat.cast_min]
    refine lt_min (cl _ _ _ hR ?_) (cl _ _ _ hP ?_) <;> push_cast <;> nlinarith

/-- The ends stay in the range of the tables. -/
theorem chord_range : 67108864 - 14100001 ≤ lo2 P R D hu hv x j ∧ hi2 P R D hu hv x j ≤ 67108864 + 14100001 := by
  have hP' : (0 : ℝ) < P := by exact_mod_cast hP
  have hR' : (0 : ℝ) < R := by exact_mod_cast hR
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have hD2 : (0 : ℝ) < D ^ 2 := by positivity
  have k : ((R : ℝ) * hu + P * hv) * D ≤ 14100000 * D ^ 2 := by
    rw [sq, ← mul_assoc]; exact mul_le_mul_of_nonneg_right hH hD'.le
  have fl : ∀ A B Q : ℕ, 0 < Q → (A : ℝ) - B < (((A - B) / Q : ℕ) + 1 : ℝ) * Q := by
    intro A B Q hQ
    have a := Nat.div_add_mod (A - B) Q
    have b := Nat.mod_lt (A - B) hQ
    have c : A < ((A - B) / Q + 1) * Q + B := by
      have : ((A - B) / Q + 1) * Q = Q * ((A - B) / Q) + Q := by ring
      omega
    have : (A : ℝ) < (((A - B) / Q : ℕ) + 1 : ℝ) * Q + B := by exact_mod_cast c
    linarith
  have cl : ∀ A B Q : ℕ, 0 < Q → B ≤ A → ((Lines.ceil (A - B) Q : ℕ) - 1 : ℝ) * Q < (A : ℝ) - B := by
    intro A B Q hQ hBA
    have := ceil_mul_lt (A - B) hQ
    have : ((Lines.ceil (A - B) Q * Q : ℕ) : ℝ) < ((A - B + Q : ℕ) : ℝ) := by exact_mod_cast this
    push_cast [Nat.cast_sub hBA] at this
    linarith
  constructor
  · have l1 := (fl (67108864 * R + P * (x + 16777216)) (P * ((j + 1) * 4194304) + hu * D) R hR).trans_le
      (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.2 (le_max_left _ ((67108864 * P + R * ((j + 1) * 4194304) - (R * (x + 16777216) + hv * D)) / P))) (1 : ℝ)) hR'.le)
    have l2 := (fl (67108864 * P + R * ((j + 1) * 4194304)) (R * (x + 16777216) + hv * D) P hP).trans_le
      (mul_le_mul_of_nonneg_right (add_le_add_left (Nat.cast_le.2 (le_max_right ((67108864 * R + P * (x + 16777216) - (P * ((j + 1) * 4194304) + hu * D)) / R) _)) (1 : ℝ)) hP'.le)
    change _ < ((lo2 P R D hu hv x j : ℕ) + 1 : ℝ) * R at l1
    change _ < ((lo2 P R D hu hv x j : ℕ) + 1 : ℝ) * P at l2
    push_cast at l1 l2
    have a1 := mul_lt_mul_of_pos_left l1 hR'
    have a2 := mul_lt_mul_of_pos_left l2 hP'
    have : (67108864 - 14100001 : ℝ) < lo2 P R D hu hv x j := by
      refine lt_of_mul_lt_mul_right ?_ hD2.le
      rw [← hPR] at k ⊢
      nlinarith
    have : ((67108864 - 14100001 : ℕ) : ℝ) < lo2 P R D hu hv x j := by push_cast; linarith
    exact (Nat.cast_lt.1 this).le
  · -- one of the two numerators may be truncated to zero; then the end is zero
    by_contra hc
    rw [not_le] at hc
    have b1 : hi2 P R D hu hv x j ≤ Lines.ceil (67108864 * R + hu * D + P * (x + 16777216) - P * ((j + 1) * 4194304)) R := min_le_left _ _
    have b2 : hi2 P R D hu hv x j ≤ Lines.ceil (67108864 * P + R * ((j + 1) * 4194304) + hv * D - R * (x + 16777216)) P := min_le_right _ _
    have z : ∀ Q : ℕ, 0 < Q → Lines.ceil 0 Q = 0 := fun Q hQ => by
      rw [Lines.ceil, zero_add]; exact Nat.div_eq_of_lt (by omega)
    have c1 : P * ((j + 1) * 4194304) ≤ 67108864 * R + hu * D + P * (x + 16777216) := by
      by_contra h; rw [Nat.sub_eq_zero_of_le (not_le.1 h).le, z _ hR] at b1; omega
    have c2 : R * (x + 16777216) ≤ 67108864 * P + R * ((j + 1) * 4194304) + hv * D := by
      by_contra h; rw [Nat.sub_eq_zero_of_le (not_le.1 h).le, z _ hP] at b2; omega
    have l1 := cl _ _ _ hR c1
    have l2 := cl _ _ _ hP c2
    have b1' : (hi2 P R D hu hv x j : ℝ) ≤ _ := Nat.cast_le.2 b1
    have b2' : (hi2 P R D hu hv x j : ℝ) ≤ _ := Nat.cast_le.2 b2
    have l1 := (mul_le_mul_of_nonneg_right (sub_le_sub_right b1' 1) hR'.le).trans_lt l1
    have l2 := (mul_le_mul_of_nonneg_right (sub_le_sub_right b2' 1) hP'.le).trans_lt l2
    push_cast at l1 l2
    have a1 := mul_lt_mul_of_pos_left l1 hR'
    have a2 := mul_lt_mul_of_pos_left l2 hP'
    have : (hi2 P R D hu hv x j : ℝ) < 67108864 + 14100001 := by
      refine lt_of_mul_lt_mul_right ?_ hD2.le
      rw [← hPR] at k ⊢
      nlinarith
    have : hi2 P R D hu hv x j < 67108864 + 14100001 := by exact_mod_cast this
    omega

end chord

end SquareCover.Sound
