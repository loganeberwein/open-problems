import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-! Inequalities used in the proof of Lemma D5 (five squares do not cover the hole with four sagging sides), Section G.
`a = tan (θ/2)` for the tilt of `C`, `f = tan (φ/2)` for the tilt of `E`; `a, f ≤ √2 - 1` is written `a² + 2a ≤ 1`. -/
namespace SquareCover.Sound.Hole

/-- Lemma U: a unit square that contains `(0,0)` and `(1,0)` stays in `|y| ≤ 1`. -/
theorem lemmaU {c s x y : ℝ} (hc : 0 < c) (hs : 0 ≤ s) (h1 : c ^ 2 + s ^ 2 = 1)
    (hu : c * x + s * y ≤ 1) (hv : -s * x + c * y ≤ 1 - s) : y ≤ 1 := by
  have h : (c ^ 2 + s ^ 2) * y ≤ s + c * (1 - s) := by nlinarith
  rw [h1] at h; nlinarith [mul_nonneg (sub_nonneg.2 (show c ≤ 1 by nlinarith)) (sub_nonneg.2 (show s ≤ 1 by nlinarith))]

/-- The core: the two gaps left by a tilted `C` do not fit into a tilted `E`. -/
theorem core {a f : ℝ} (ha : 0 < a) (ha1 : a < 1) (h1 : 2 * a ≤ f * (1 + a)) (h2 : 2 * f ≤ a * (1 + f)) : False := by
  have hf : 0 < f := by nlinarith
  nlinarith [mul_pos ha hf]

theorem long_one {a f k : ℝ} (ha : 0 < a) (ha1 : a ^ 2 + 2 * a ≤ 1) (hk : k * (1 - a ^ 2) ≤ a ^ 2) (_hf1 : 0 < f)
    (h1 : 2 * a ≤ (f + k) * (1 + a)) (h2 : 2 * f ≤ a * (1 + f)) : False := by
  have ha2 : a < 1 / 2 := by nlinarith
  have h3 : 2 * a * (1 - a) - a ^ 2 ≤ f * (1 - a ^ 2) := by nlinarith
  have h4 : f * (2 - a) ≤ a := by nlinarith
  have h5 : (2 * a * (1 - a) - a ^ 2) * (2 - a) ≤ a * (1 - a ^ 2) := by
    nlinarith [mul_le_mul_of_nonneg_right h3 (show (0 : ℝ) ≤ 2 - a by linarith), mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 - a ^ 2 by nlinarith)]
  nlinarith [mul_pos ha (mul_pos (show 0 < 1 - 2 * a by linarith) (show 0 < 3 - 2 * a by linarith))]

theorem long_two {a f k : ℝ} (ha : 0 < a) (ha1 : a ^ 2 + 2 * a ≤ 1) (hk : k * (1 - a ^ 2) ≤ a ^ 2)
    (h1 : 2 * a ≤ f * (1 + a)) (h2 : 2 * f ≤ (a + k) * (1 + f)) : False := by
  have ha2 : a < 0.4143 := by nlinarith
  have hf : 0 < f := by nlinarith
  have h3 : 2 * f * (1 - a ^ 2) ≤ (a * (1 - a ^ 2) + a ^ 2) * (1 + f) := by
    nlinarith [mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ 1 - a ^ 2 by nlinarith), mul_le_mul_of_nonneg_right hk (show (0 : ℝ) ≤ 1 + f by linarith)]
  set g := a * (1 - a ^ 2) + a ^ 2 with hg
  have h4 : f * (2 * (1 - a ^ 2) - g) ≤ g := by linarith
  have hp : 0 < 2 * (1 - a ^ 2) - g := by rw [hg]; nlinarith [mul_pos ha ha]
  have h5 : 2 * a * (2 * (1 - a ^ 2) - g) ≤ g * (1 + a) := by
    nlinarith [mul_le_mul_of_nonneg_right h1 hp.le, mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ 1 + a by linarith)]
  have h6 : 2 * (2 * (1 - a ^ 2) - (a * (1 - a ^ 2) + a ^ 2)) ≤ ((1 - a ^ 2) + a) * (1 + a) := by
    by_contra h; push Not at h; rw [hg] at h5; nlinarith [mul_lt_mul_of_pos_left h ha]
  nlinarith [mul_pos ha ha, mul_pos ha (mul_pos ha ha)]

theorem long_three {a f k : ℝ} (ha : 0 < a) (ha1 : a ^ 2 + 2 * a ≤ 1) (hf : 0 < f) (hf1 : f ^ 2 + 2 * f ≤ 1)
    (hk : k * (1 - a ^ 2) ≤ a ^ 2) (h1 : 1 - a - k ≤ f) (h2 : 2 * a * (1 + f) ≤ (1 - f) * (1 + a)) : False := by
  have hf2 : f < 0.4143 := by nlinarith
  have ha2 : a < 0.4143 := by nlinarith
  have h3 : (1 - a - f) * (1 - a ^ 2) ≤ a ^ 2 := by nlinarith [mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 1 - a ^ 2 by nlinarith)]
  have h4 : 0.38 < a := by
    by_contra h; push Not at h
    nlinarith [mul_nonneg (show (0:ℝ) ≤ 0.38 - a by linarith) ha.le, mul_pos (show 0 < 0.4143 - f by linarith) (show 0 < 1 - a ^ 2 by nlinarith)]
  have h5 : 0.38 < f := by nlinarith [mul_pos (show 0 < 0.4143 - a by linarith) (show 0 < a by linarith)]
  nlinarith [mul_pos (show 0 < a - 0.38 by linarith) (show 0 < f - 0.38 by linarith)]

end SquareCover.Sound.Hole
