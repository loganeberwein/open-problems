import SquareCover.Sound.AffTiny2

/-! Tiny tilts on a side, part 3: the chords in terms of `t = tan (θ/2)`. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- `cos θ`, `sin θ`, `tan θ`, `1/(2 cos θ)`. -/
noncomputable def co (t : ℝ) : ℝ := (1 - t ^ 2) / (1 + t ^ 2)
noncomputable def si (t : ℝ) : ℝ := 2 * t / (1 + t ^ 2)
noncomputable def ta (t : ℝ) : ℝ := 2 * t / (1 - t ^ 2)
noncomputable def hc (t : ℝ) : ℝ := (1 + t ^ 2) / (2 * (1 - t ^ 2))

/-- Ends of the chord at distance `f` above the centre: long sides `Lr, Rr`, short sides `Tl, Br`. -/
noncomputable def Lr (t f : ℝ) : ℝ := -f * ta t - hc t
noncomputable def Rr (t f : ℝ) : ℝ := -f * ta t + hc t
noncomputable def Tl (t f : ℝ) : ℝ := (f * co t - 1 / 2) / si t
noncomputable def Br (t f : ℝ) : ℝ := (f * co t + 1 / 2) / si t

section
variable {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64)
include t0 t1

theorem tsq : 0 < t ^ 2 ∧ t ^ 2 ≤ 1 / 4096 := ⟨by positivity, by nlinarith⟩
theorem pP : 0 < 1 - t ^ 2 := by have := (tsq t0 t1).2; linarith
theorem co_pos : 0 < co t := div_pos (pP t0 t1) (by positivity)
theorem si_pos : 0 < si t := by unfold si; positivity
theorem co_si : co t ^ 2 + si t ^ 2 = 1 := by unfold co si; field_simp; ring
theorem si_le : si t ≤ co t := by unfold co si; gcongr; nlinarith

/-- The chord on a horizontal line. -/
theorem chord_h {z : ℝ × ℝ} {x Y : ℝ} (h : (x, Y) ∈ openSq 1 z (co t) (si t)) :
    z.1 + Lr t (Y - z.2) ≤ x ∧ x ≤ z.1 + Rr t (Y - z.2) ∧ z.1 + Tl t (Y - z.2) ≤ x ∧ x ≤ z.1 + Br t (Y - z.2) := by
  obtain ⟨a, b⟩ := h
  have c0 := co_pos t0 t1
  have s0 := si_pos t0 t1
  have P := pP t0 t1
  unfold uc at a; unfold vc at b
  rw [abs_lt] at a b
  simp only at a b
  have e1 : ta t = si t / co t := by unfold ta si co; field_simp
  have e2 : hc t = 1 / 2 / co t := by unfold hc co; field_simp
  have l1 : (-((Y - z.2) * si t) - 1 / 2) / co t < x - z.1 := by rw [div_lt_iff₀ c0]; linarith [a.1]
  have l2 : x - z.1 < (-((Y - z.2) * si t) + 1 / 2) / co t := by rw [lt_div_iff₀ c0]; linarith [a.2]
  have l3 : ((Y - z.2) * co t - 1 / 2) / si t < x - z.1 := by rw [div_lt_iff₀ s0]; linarith [b.2]
  have l4 : x - z.1 < ((Y - z.2) * co t + 1 / 2) / si t := by rw [lt_div_iff₀ s0]; linarith [b.1]
  have f1 : Lr t (Y - z.2) = (-((Y - z.2) * si t) - 1 / 2) / co t := by unfold Lr; rw [e1, e2]; ring
  have f2 : Rr t (Y - z.2) = (-((Y - z.2) * si t) + 1 / 2) / co t := by unfold Rr; rw [e1, e2]; ring
  unfold Tl Br
  rw [f1, f2]
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- The chord on a vertical line at distance `e` to the right of the centre. -/
theorem chord_v {z : ℝ × ℝ} {X y : ℝ} (h : (X, y) ∈ openSq 1 z (co t) (si t)) :
    z.2 + (X - z.1) * ta t - hc t ≤ y ∧ y ≤ z.2 + (X - z.1) * ta t + hc t ∧
      z.2 - (1 / 2 + (X - z.1) * co t) / si t ≤ y ∧ y ≤ z.2 + (1 / 2 - (X - z.1) * co t) / si t := by
  obtain ⟨a, b⟩ := h
  have c0 := co_pos t0 t1
  have s0 := si_pos t0 t1
  have P := pP t0 t1
  unfold uc at a; unfold vc at b
  rw [abs_lt] at a b
  simp only at a b
  have e1 : ta t = si t / co t := by unfold ta si co; field_simp
  have e2 : hc t = 1 / 2 / co t := by unfold hc co; field_simp
  have l1 : ((X - z.1) * si t - 1 / 2) / co t < y - z.2 := by rw [div_lt_iff₀ c0]; linarith [b.1]
  have l2 : y - z.2 < ((X - z.1) * si t + 1 / 2) / co t := by rw [lt_div_iff₀ c0]; linarith [b.2]
  have l3 : -(1 / 2 + (X - z.1) * co t) / si t < y - z.2 := by rw [div_lt_iff₀ s0]; linarith [a.1]
  have l4 : y - z.2 < (1 / 2 - (X - z.1) * co t) / si t := by rw [lt_div_iff₀ s0]; linarith [a.2]
  have f1 : (X - z.1) * ta t - hc t = ((X - z.1) * si t - 1 / 2) / co t := by rw [e1, e2]; ring
  have f2 : (X - z.1) * ta t + hc t = ((X - z.1) * si t + 1 / 2) / co t := by rw [e1, e2]; ring
  rw [neg_div] at l3
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-- A line at distance more than the half width of the square is not met. -/
theorem far_h {z p : ℝ × ℝ} (h : p ∈ openSq 1 z (co t) (si t)) : |p.1 - z.1| < (co t + si t) / 2 ∧ |p.2 - z.2| < (co t + si t) / 2 := by
  obtain ⟨a, b⟩ := h
  have c0 := co_pos t0 t1
  have s0 := si_pos t0 t1
  have h1 := co_si t0 t1
  have e1 : p.1 - z.1 = uc z (co t) (si t) p * co t - vc z (co t) (si t) p * si t := by unfold uc vc; linear_combination -(p.1 - z.1) * h1
  have e2 : p.2 - z.2 = uc z (co t) (si t) p * si t + vc z (co t) (si t) p * co t := by unfold uc vc; linear_combination -(p.2 - z.2) * h1
  have m : ∀ {u w : ℝ}, |u| < 1 / 2 → 0 < w → |u * w| < w / 2 := fun {u w} hu hw => by rw [abs_mul, abs_of_pos hw]; nlinarith
  constructor
  · rw [e1]; refine (abs_sub _ _).trans_lt ?_; have := m a c0; have := m b s0; linarith
  · rw [e2]; refine (abs_add_le _ _).trans_lt ?_; have := m a s0; have := m b c0; linarith

theorem half_w : (co t + si t) / 2 = 1 / 2 + t * (1 - t) / (1 + t ^ 2) := by unfold co si; field_simp; ring
theorem half_d : (co t - si t) / 2 = 1 / 2 - t * (1 + t) / (1 + t ^ 2) := by unfold co si; field_simp; ring
theorem hh_bd : 0 < t * (1 - t) / (1 + t ^ 2) ∧ t * (1 - t) / (1 + t ^ 2) ≤ t := by
  have : 0 < 1 - t := by linarith
  refine ⟨by positivity, ?_⟩
  rw [div_le_iff₀ (by positivity)]; nlinarith [tsq t0 t1]
theorem hc_eq : hc t = 1 / 2 + t ^ 2 / (1 - t ^ 2) := by have := pP t0 t1; unfold hc; field_simp; ring
theorem kp : 0 < t ^ 2 / (1 - t ^ 2) ∧ t ^ 2 / (1 - t ^ 2) ≤ 1 / 4000 := by
  have P := pP t0 t1
  obtain ⟨a, b⟩ := tsq t0 t1
  exact ⟨div_pos a P, by rw [div_le_iff₀ P]; linarith⟩
theorem ta_bd : 0 < ta t ∧ ta t ≤ 1 / 31 := by
  have P := pP t0 t1
  unfold ta
  exact ⟨by positivity, by rw [div_le_iff₀ P]; nlinarith [tsq t0 t1]⟩
end

/-! ### Rows in polynomial form; `E = (1 + t²)(1 - t²)` -/

section
variable {t E : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = (1 + t ^ 2) * (1 - t ^ 2)) {j : ℕ} (hj : j < 12) {x f : ℝ} {n g b : ℕ}
include t0 t1 hE

theorem E_pos : 0 < E := by rw [hE]; exact mul_pos (by positivity) (pP t0 t1)
theorem hcE : (2 * hc t) * E = (1 + t ^ 2) ^ 2 := by have := pP t0 t1; rw [hE]; unfold hc; field_simp
theorem taE : ta t * E = 2 * t * (1 + t ^ 2) := by have := pP t0 t1; rw [hE]; unfold ta; field_simp

theorem row_full (hj : j < 12) (hn : nr j = n) (hf : fr j = g) (m1 : n ≤ b) (m2 : g ≤ b) (hx : 1 ≤ x + Lr t f) (hx' : x + Rr t f ≤ 9) :
    rm j (x + Lr t f) (x + Rr t f) * E ≤ (n + g) / 2 * E + b * (2 * t ^ 2 * (1 + t ^ 2)) := by
  have E0 := E_pos t0 t1 hE
  have l : (x + Rr t f) - (x + Lr t f) = 2 * hc t := by unfold Rr Lr; ring
  have h2 : 1 ≤ 2 * hc t := by rw [hc_eq t0 t1]; linarith [(kp t0 t1).1]
  have := rm_full hj (l := x + Lr t f) (h := x + Rr t f) (by linarith) (by linarith) (by linarith) (b := b) (by rw [hn]; exact_mod_cast m1) (by rw [hf]; exact_mod_cast m2) (by rw [l]; exact h2)
  rw [l, hn, hf] at this
  have k := mul_le_mul_of_nonneg_right this E0.le
  refine k.trans (le_of_eq ?_)
  have e := hcE t0 t1 hE
  linear_combination (b : ℝ) * e - (b : ℝ) * hE

end

section
variable {t E q : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = (1 + t ^ 2) * (1 - t ^ 2)) (q0 : t ≤ q) (q1 : q ≤ 1)
include t0 t1

/-- `y - b/4` in the near case. -/
noncomputable def off (t q : ℝ) : ℝ := t * (2 * q - 1 - t) / (1 + t ^ 2)

include q0 q1 in
theorem off_bd : -(t * (1 - t) / (1 + t ^ 2)) ≤ off t q ∧ off t q ≤ t * (1 - t) / (1 + t ^ 2) := by
  unfold off
  rw [← neg_div]
  constructor <;> gcongr <;> nlinarith

theorem len_top : (Rr t (1 / 2 - off t q) - Tl t (1 / 2 - off t q)) = (q - t) * (1 + t ^ 2) / (1 - t ^ 2) := by
  have := pP t0 t1
  unfold Rr Tl off ta hc co si; field_simp; ring
theorem len_bot : (Br t (-(1 / 2) - off t q) - Lr t (-(1 / 2) - off t q)) = (1 - q) * (1 + t ^ 2) / (1 - t ^ 2) := by
  have := pP t0 t1
  unfold Lr Br off ta hc co si; field_simp; ring
theorem overlap : Br t (-(1 / 2) - off t q) - Tl t (1 / 2 - off t q) = t := by
  have := pP t0 t1
  unfold Tl Br off co si; field_simp; ring
theorem span : Rr t (1 / 2 - off t q) - Lr t (-(1 / 2) - off t q) = 1 - 2 * t / (1 + t) := by
  have := pP t0 t1
  have h2 : 0 < 1 - t := by linarith
  have e : 1 - t ^ 2 = (1 - t) * (1 + t) := by ring
  unfold Rr Lr off ta hc; rw [e]; field_simp; ring

include hE in
theorem lenE (p : ℝ) : p * (1 + t ^ 2) / (1 - t ^ 2) * E = p * (1 + t ^ 2) ^ 2 := by
  have := pP t0 t1
  rw [hE]; field_simp

end

end SquareCover.Sound
