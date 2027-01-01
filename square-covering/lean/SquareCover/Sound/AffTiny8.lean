import SquareCover.Sound.AffTiny7
import SquareCover.Aff.PolyCheck

/-! Tiny tilts on a side, part 8: two small lemmas for the generated cases. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Lower short row without mass near the integer lines, when the square meets two integer lines. -/
theorem rZP {t E q δ : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = (1 + t ^ 2) * (1 - t ^ 2)) (q0 : t ≤ q) (q1 : q ≤ 1) (hd : -h0 t ≤ δ ∧ δ ≤ h0 t)
    {a : ℕ} (j : ℕ) (ha : a = j + 7) (hj : j < 12) {g : ℕ} (hn : nr j = 0) (hg : fr j = g) :
    let r := rr a (13 / 4 - δ + Lr t (-(1 / 2) - off t q)) (13 / 4 - δ + Br t (-(1 / 2) - off t q)) * E
    r ≤ g * 0 ∨ r ≤ g * (t * E + t * (1 + t ^ 2) + t ^ 2 * (1 + t ^ 2) + (1 - q) * (1 + t ^ 2) ^ 2 - 1 / 4 * E) := by
  intro r
  have hb : h0 t ≤ t := (hh_bd t0 t1).2
  have E0 := E_pos t0 t1 hE
  have ts := tsq t0 t1
  have Eb : 99 / 100 ≤ E := by rw [hE]; nlinarith
  have hs : (1 + t ^ 2) ^ 2 = E + 2 * t ^ 2 * (1 + t ^ 2) := by rw [hE]; ring
  have k := rZO t0 t1 hE (x := 13 / 4 - δ) (by linarith) (by linarith) q0 q1 j ha hj hn hg (by linarith) (by linarith)
  simp only at k
  have g0 : (0 : ℝ) ≤ g := Nat.cast_nonneg _
  have d1 : -(δ * E) ≤ t * E := by nlinarith
  have d2 : δ * E ≤ t * E := by nlinarith
  have q2 : t ^ 2 * (2 * q - 1 - t) ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith) ts.1.le
  have q3 : -(t ^ 2 * 2) ≤ t ^ 2 * (2 * q - 1 - t) := by nlinarith
  have t4 : 0 ≤ t ^ 2 * t ^ 2 := by positivity
  have tE : t * E ≤ t := by rw [hE]; nlinarith [mul_nonneg t0.le t4]
  rcases k with k | k | k | k
  · exact .inl (by linarith)
  · refine .inl (k.trans (mul_le_mul_of_nonneg_left ?_ g0))
    rw [hs]; nlinarith
  · refine .inr (k.trans (mul_le_mul_of_nonneg_left ?_ g0))
    nlinarith
  · refine .inr (k.trans (mul_le_mul_of_nonneg_left ?_ g0))
    have : 0 ≤ t * (1 + t ^ 2) := by positivity
    nlinarith

theorem aff_two {f0 f1 u L H : ℝ} (h1 : L ≤ u) (h2 : u ≤ H) (A : f0 + f1 * L ≤ 0) (B : f0 + f1 * H ≤ 0) : f0 + f1 * u ≤ 0 := by
  rcases le_total 0 f1 with h | h
  · nlinarith [mul_le_mul_of_nonneg_left h2 h]
  · nlinarith [mul_le_mul_of_nonpos_left h1 h]

end SquareCover.Sound
