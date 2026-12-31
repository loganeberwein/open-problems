import SquareCover.Principle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-! Lemmas 1–3 (Section S) and H1–H2 (Section H): geometry of a tilted square. All proved. -/

namespace SquareCover.Sound

open Real

/-! ### Lemma 1 -/

theorem frame_u (z z₀ p : ℝ × ℝ) (θ θ₀ : ℝ) :
    uc z₀ (cos θ₀) (sin θ₀) p = uc z (cos θ) (sin θ) p * cos (θ - θ₀) - vc z (cos θ) (sin θ) p * sin (θ - θ₀)
      + ((z.1 - z₀.1) * cos θ₀ + (z.2 - z₀.2) * sin θ₀) := by
  simp only [uc, vc, cos_sub, sin_sub]
  linear_combination (-(p.1 - z.1) * cos θ₀ - (p.2 - z.2) * sin θ₀) * (sin_sq_add_cos_sq θ)

theorem frame_v (z z₀ p : ℝ × ℝ) (θ θ₀ : ℝ) :
    vc z₀ (cos θ₀) (sin θ₀) p = uc z (cos θ) (sin θ) p * sin (θ - θ₀) + vc z (cos θ) (sin θ) p * cos (θ - θ₀)
      + (-(z.1 - z₀.1) * sin θ₀ + (z.2 - z₀.2) * cos θ₀) := by
  simp only [uc, vc, cos_sub, sin_sub]
  linear_combination ((p.1 - z.1) * sin θ₀ - (p.2 - z.2) * cos θ₀) * (sin_sq_add_cos_sq θ)

/-- **Lemma 1.** Squares near a configuration lie in one rectangle. -/
theorem lemma1 {z z₀ p : ℝ × ℝ} {θ θ₀ φ dx dy : ℝ} (hθ : |θ - θ₀| ≤ φ) (hx : |z.1 - z₀.1| ≤ dx)
    (hy : |z.2 - z₀.2| ≤ dy) (hp : p ∈ openSq 1 z (cos θ) (sin θ)) :
    |uc z₀ (cos θ₀) (sin θ₀) p| < 1 / 2 + φ / 2 + |cos θ₀| * dx + |sin θ₀| * dy ∧
    |vc z₀ (cos θ₀) (sin θ₀) p| < 1 / 2 + φ / 2 + |sin θ₀| * dx + |cos θ₀| * dy := by
  obtain ⟨hu, hv⟩ := hp
  have hc : |cos (θ - θ₀)| ≤ 1 := abs_cos_le_one _
  have hs : |sin (θ - θ₀)| ≤ φ := (abs_sin_le_abs (x := θ - θ₀)).trans hθ
  have hφ : 0 ≤ φ := (abs_nonneg _).trans hθ
  have dx0 : 0 ≤ dx := (abs_nonneg _).trans hx
  have dy0 : 0 ≤ dy := (abs_nonneg _).trans hy
  set U := uc z (cos θ) (sin θ) p
  set V := vc z (cos θ) (sin θ) p
  have hU0 := abs_nonneg U
  have hV0 := abs_nonneg V
  have key : ∀ a b : ℝ, |a| < 1 / 2 → |b| < 1 / 2 → |a * cos (θ - θ₀)| + |b * sin (θ - θ₀)| < 1 / 2 + φ / 2 := by
    intro a b ha hb
    rw [abs_mul, abs_mul]
    have h1 : |a| * |cos (θ - θ₀)| ≤ |a| := mul_le_of_le_one_right (abs_nonneg _) hc
    have h2 : |b| * |sin (θ - θ₀)| ≤ 1 / 2 * φ := mul_le_mul hb.le hs (abs_nonneg _) (by norm_num)
    linarith
  have bd : ∀ a b : ℝ, |(z.1 - z₀.1) * a| ≤ |a| * dx ∧ |(z.2 - z₀.2) * b| ≤ |b| * dy := by
    intro a b
    constructor
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    · rw [abs_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  constructor
  · rw [frame_u z z₀ p θ θ₀]
    have k := key U V hu hv
    obtain ⟨b1, b2⟩ := bd (cos θ₀) (sin θ₀)
    have t1 := abs_add_le (U * cos (θ - θ₀) - V * sin (θ - θ₀)) ((z.1 - z₀.1) * cos θ₀ + (z.2 - z₀.2) * sin θ₀)
    have t2 := abs_sub (U * cos (θ - θ₀)) (V * sin (θ - θ₀))
    have t3 := abs_add_le ((z.1 - z₀.1) * cos θ₀) ((z.2 - z₀.2) * sin θ₀)
    linarith
  · rw [frame_v z z₀ p θ θ₀]
    have k := key V U hv hu
    obtain ⟨b1, b2⟩ := bd (sin θ₀) (cos θ₀)
    have t1 := abs_add_le (U * sin (θ - θ₀) + V * cos (θ - θ₀)) (-(z.1 - z₀.1) * sin θ₀ + (z.2 - z₀.2) * cos θ₀)
    have t2 := abs_add_le (U * sin (θ - θ₀)) (V * cos (θ - θ₀))
    have t3 := abs_add_le (-(z.1 - z₀.1) * sin θ₀) ((z.2 - z₀.2) * cos θ₀)
    have e : |-(z.1 - z₀.1) * sin θ₀| = |(z.1 - z₀.1) * sin θ₀| := by rw [neg_mul, abs_neg]
    linarith

/-- The tilt with half-angle tangent `t`. -/
noncomputable def ang (t : ℝ) : ℝ := 2 * arctan t

theorem arctan_lip (a b : ℝ) : |arctan a - arctan b| ≤ |a - b| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := arctan) (s := Set.univ) (C := 1) (x := b) (y := a)
    (fun x _ => differentiableAt_arctan x) (fun x _ => by
      rw [Real.deriv_arctan, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      show 1 / (1 + x ^ 2) ≤ 1
      rw [one_div]
      exact inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg x])) convex_univ (Set.mem_univ _) (Set.mem_univ _)
  simpa using h

/-- `φ = 2 |t - t₀|` is allowed in Lemma 1. -/
theorem lemma1_ang (t t₀ : ℝ) : |ang t - ang t₀| ≤ 2 * |t - t₀| := by
  rw [ang, ang, ← mul_sub, abs_mul, abs_two]
  exact mul_le_mul_of_nonneg_left (arctan_lip t t₀) (by norm_num)

theorem cos_ang (t : ℝ) : cos (ang t) = (1 - t ^ 2) / (1 + t ^ 2) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  rw [ang, cos_two_mul, cos_sq_arctan]; field_simp; ring

theorem sin_ang (t : ℝ) : sin (ang t) = 2 * t / (1 + t ^ 2) := by
  have h : 0 < 1 + t ^ 2 := by positivity
  have hs : 0 < √(1 + t ^ 2) := sqrt_pos.2 h
  rw [ang, sin_two_mul, sin_arctan, cos_arctan]
  field_simp
  rw [sq_sqrt h.le]

/-! ### Lemma 2 -/

/-- **Lemma 2.** The chord of a rectangle (half sides `hu`, `hv`, axes `(c,s)`, `(-s,c)`) on the line at distance `d`. -/
theorem lemma2 {c s hu hv d w : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (|c * d + s * w| < hu ∧ |-s * d + c * w| < hv) ↔
      max ((-hu - c * d) / s) ((-hv + s * d) / c) < w ∧ w < min ((hu - c * d) / s) ((hv + s * d) / c) := by
  rw [abs_lt, abs_lt, max_lt_iff, lt_min_iff, div_lt_iff₀ hs, div_lt_iff₀ hc, lt_div_iff₀ hs, lt_div_iff₀ hc]
  constructor
  · rintro ⟨⟨a, b⟩, e, f⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, e, f⟩; exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-! ### Lemma 3 (`c = (1-t²)/(1+t²)`, `s = 2t/(1+t²)`) -/

/-- Chord of `openSq 1` on a vertical line at distance `d`: bounds from the sides along `(c,s)`. -/
theorem lemma3_vert {c s d w : ℝ} (hc : 0 < c) (h : |-d * s + w * c| < 1 / 2) :
    s / c * d - 1 / (2 * c) < w ∧ w < s / c * d + 1 / (2 * c) := by
  rw [abs_lt] at h
  constructor
  · rw [div_mul_eq_mul_div, div_sub_div _ _ hc.ne' (by positivity), div_lt_iff₀ (by positivity)]; nlinarith
  · rw [div_mul_eq_mul_div, div_add_div _ _ hc.ne' (by positivity), lt_div_iff₀ (by positivity)]; nlinarith

/-- The same for a horizontal line at height `d`. -/
theorem lemma3_horiz {c s d w : ℝ} (hc : 0 < c) (h : |w * c + d * s| < 1 / 2) :
    -(s / c * d) - 1 / (2 * c) < w ∧ w < -(s / c * d) + 1 / (2 * c) := by
  have := lemma3_vert (s := s) (d := -d) (w := w) hc (by rw [show -(-d) * s + w * c = w * c + d * s by ring]; exact h)
  constructor <;> [have := this.1; have := this.2] <;> linarith [show s / c * -d = -(s / c * d) by ring]

/-- Offset `x = u s` near a grid line, vertical line at distance `d = 1/2 - u s`: the chord ends below `t/2 + c u`. -/
theorem lemma3_near {t u w : ℝ} (ht : 0 < t) (c s : ℝ) (hc : c = (1 - t ^ 2) / (1 + t ^ 2)) (hs : s = 2 * t / (1 + t ^ 2))
    (h : (1 / 2 - u * s) * c + w * s < 1 / 2) : w < t / 2 + c * u := by
  have h1 : 0 < 1 + t ^ 2 := by positivity
  have hs0 : 0 < s := by rw [hs]; positivity
  have e : 1 - c = t * s := by rw [hc, hs]; field_simp; ring
  have : s * w < s * (t / 2 + c * u) := by nlinarith
  exact lt_of_mul_lt_mul_left this hs0.le

/-- For tilt `0` that line misses the open square. -/
theorem lemma3_zero (w : ℝ) : ¬ |(1 / 2 : ℝ) * 1 + w * 0| < 1 / 2 := by norm_num

/-! ### H1, H2 -/

/-- **Lemma H1.** Secant enclosure of a convex function on `[a,b]`, midpoint form. -/
theorem lemmaH1 {f : ℝ → ℝ} {a b τ : ℝ} (hab : a ≤ b) (hf : ConvexOn ℝ (Set.Icc a b) f) (h1 : -1 ≤ τ) (h2 : τ ≤ 1) :
    |f ((a + b) / 2 + (b - a) / 2 * τ) - (f ((a + b) / 2) + (f b - f a) / 2 * τ)| ≤
      |(f a + f b) / 2 - f ((a + b) / 2)| := by
  have ma : a ∈ Set.Icc a b := ⟨le_refl _, hab⟩
  have mb : b ∈ Set.Icc a b := ⟨hab, le_refl _⟩
  have sec : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 → f ((a + b) / 2 + (b - a) / 2 * σ) ≤ (f a + f b) / 2 + (f b - f a) / 2 * σ := by
    intro σ l u
    have := hf.2 ma mb (show 0 ≤ (1 - σ) / 2 by linarith) (show 0 ≤ (1 + σ) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at this
    rw [show (1 - σ) / 2 * a + (1 + σ) / 2 * b = (a + b) / 2 + (b - a) / 2 * σ by ring] at this
    linarith
  have mem : ∀ σ : ℝ, -1 ≤ σ → σ ≤ 1 → (a + b) / 2 + (b - a) / 2 * σ ∈ Set.Icc a b := by
    intro σ l u; constructor <;> nlinarith
  have mid := hf.2 (mem τ h1 h2) (mem (-τ) (by linarith) (by linarith)) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at mid
  rw [show 1 / 2 * ((a + b) / 2 + (b - a) / 2 * τ) + 1 / 2 * ((a + b) / 2 + (b - a) / 2 * -τ) = (a + b) / 2 by ring] at mid
  have s1 := sec τ h1 h2
  have s2 := sec (-τ) (by linarith) (by linarith)
  have s0 := sec 0 (by norm_num) (by norm_num)
  simp only [mul_zero, add_zero] at s0
  rw [abs_of_nonneg (by linarith : 0 ≤ (f a + f b) / 2 - f ((a + b) / 2)), abs_le]
  constructor <;> linarith

/-- **Lemma H2.** Product of an enclosed function with an affine coordinate. -/
theorem lemmaH2 {φ m H g e₀ w ξ τ : ℝ} (h : |φ - m - H * τ| ≤ g) (hw : 0 ≤ w) (hξ : |ξ| ≤ 1) (hτ : |τ| ≤ 1) :
    |φ * (e₀ + w * ξ) - (m * e₀ + m * w * ξ + H * e₀ * τ)| ≤ |H| * w + g * (|e₀| + w) := by
  have e : φ * (e₀ + w * ξ) - (m * e₀ + m * w * ξ + H * e₀ * τ) = H * (w * (τ * ξ)) + (φ - m - H * τ) * (e₀ + w * ξ) := by ring
  have a1 : |H * (w * (τ * ξ))| ≤ |H| * w := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hw]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right hw ((mul_le_of_le_one_right (abs_nonneg _) hξ).trans hτ)) (abs_nonneg _)
  have a2 : |e₀ + w * ξ| ≤ |e₀| + w := (abs_add_le _ _).trans (by
    rw [abs_mul, abs_of_nonneg hw]; linarith [mul_le_of_le_one_right hw hξ])
  have a3 : |(φ - m - H * τ) * (e₀ + w * ξ)| ≤ g * (|e₀| + w) := by
    rw [abs_mul]; exact mul_le_mul h a2 (abs_nonneg _) ((abs_nonneg _).trans h)
  rw [e]; exact (abs_add_le _ _).trans (add_le_add a1 a3)

end SquareCover.Sound
