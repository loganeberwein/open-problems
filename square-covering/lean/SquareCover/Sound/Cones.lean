import SquareCover.Sound.Area

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- The rectangle as a signed sum of four cones (off the boundary lines). -/
theorem rect_cones {a b x y : ℝ} (ha : 0 < a) (hb : 0 < b) (h : x ≠ 0 ∧ x ≠ a ∧ y ≠ 0 ∧ y ≠ b) :
    (if 0 < x ∧ x < a ∧ 0 < y ∧ y < b then (1 : ℤ) else 0) =
      (if 0 ≤ x ∧ 0 ≤ y then 1 else 0) - (if a ≤ x ∧ 0 ≤ y then 1 else 0) - (if 0 ≤ x ∧ b ≤ y then 1 else 0)
        + (if a ≤ x ∧ b ≤ y then 1 else 0) := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  rcases lt_or_gt_of_ne h1 with g1 | g1 <;> rcases lt_or_gt_of_ne h2 with g2 | g2 <;>
  rcases lt_or_gt_of_ne h3 with g3 | g3 <;> rcases lt_or_gt_of_ne h4 with g4 | g4 <;>
  first
  | (exfalso; linarith)
  | simp [g1, g2, g3, g4, g1.le, g2.le, g3.le, g4.le, not_le.2 g1, not_le.2 g2, not_le.2 g3, not_le.2 g4,
      not_lt.2 g1.le, not_lt.2 g2.le, not_lt.2 g3.le, not_lt.2 g4.le]

end SquareCover.Sound
