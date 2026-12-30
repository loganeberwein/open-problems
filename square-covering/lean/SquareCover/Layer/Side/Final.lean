/-
  **`SideInequality k` for every `k ≥ 6`.**

  A unit square tilted by `θ ∈ (0, 45°]` is handled by the exact vertex check: symbolically for
  `0 < tan(θ/2) ≤ 1/50` (`SymCert.lean`) and on 2,066 exact angles for the rest (`Data.lean`).
  The other tilts and the four sides follow from `Reduce.lean`.
-/
import SquareCover.Layer.Side.Angles
import SquareCover.Layer.Side.Data
import SquareCover.Layer.Side.SymSound
import SquareCover.Layer.Side.SymCert
import SquareCover.Layer.Side.Reduce

namespace SquareCover.Layer.Side

open MeasureTheory

set_option maxRecDepth 100000 in
theorem rows_ok : Data.angles.all rowOK = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem rows_cover : cov Data.angles 1 50 = true := by decide +kernel

/-- The mass of a unit square for lines near one side plus the area above height `3/2`. -/
theorem mu_unit_le_one (z : ℝ × ℝ) (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    mu (openSq 1 z c s) ≤ 1 := by
  refine mu_all (fun z c s h s0 sc => ?_) z c s h
  have c0 : 0 < c := s0.trans_le sc
  have c1 : (0 : ℝ) < 1 + c := by linarith
  set τ := s / (1 + c) with hτ
  have τ0 : 0 < τ := div_pos s0 c1
  have e1 : 1 + τ ^ 2 = 2 / (1 + c) := by
    rw [hτ]; field_simp; linear_combination h
  have e2 : 1 - τ ^ 2 = 2 * c / (1 + c) := by
    have : 1 - τ ^ 2 = 2 - (1 + τ ^ 2) := by ring
    rw [this, e1]; field_simp; ring
  have hc : c = (1 - τ ^ 2) / (1 + τ ^ 2) := by
    rw [e1, e2]; field_simp
  have hs : s = 2 * τ / (1 + τ ^ 2) := by
    rw [e1, hτ]; field_simp
  rcases le_or_gt τ (1 / 50) with small | large
  · exact mu_le_small τ check_angleSym z c s τ0 small hc hs
  have top : τ ≤ 207107 / 500000 := by
    have sq : s ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ s0.le sc 2
    have lc : (7071067 : ℝ) / 10000000 ≤ c := by nlinarith
    have us : s ≤ 7071068 / 10000000 := by nlinarith
    rw [hτ, div_le_iff₀ c1]; linarith
  refine mu_le_of_rows Data.angles Data.angles_ok (fun x hx => ?_) rows_cover z c s τ large top
    hc hs
  exact List.all_eq_true.1 rows_ok x hx

/-- **The side inequality.** -/
theorem sideInequality (k : ℕ) (hk : 6 ≤ k) : SideInequality k :=
  sideInequality_of mu_unit_le_one k hk

end SquareCover.Layer.Side
