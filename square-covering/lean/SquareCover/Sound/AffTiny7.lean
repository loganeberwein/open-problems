import SquareCover.Sound.AffTiny6

/-! Tiny tilts on a side, part 7: areas and integer lines in polynomial form, and the bookkeeping for the final cases. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

section
variable {t E : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = (1 + t ^ 2) * (1 - t ^ 2))
include t0 t1

theorem lZ (η : ℝ) : 0 ≤ low (co t) (si t) η := low_nn (co_pos t0 t1) (si_pos t0 t1) (si_le t0 t1)
theorem lO {η : ℝ} (h : 1 / 2 + h0 t ≤ η) : low (co t) (si t) η = 1 :=
  low_one (co_pos t0 t1) (si_pos t0 t1) (si_le t0 t1) (by rw [half_w t0 t1]; exact h)

include hE
theorem ncE (η : ℝ) : η / co t * E = η * (1 + t ^ 2) ^ 2 := by have := pP t0 t1; rw [hE]; unfold co; field_simp

theorem lM {η v : ℝ} (hη : η = v) (h : v ≤ 1 / 2 - t * (1 + t) / (1 + t ^ 2)) : 1 / 2 * E + v * (1 + t ^ 2) ^ 2 ≤ low (co t) (si t) η * E := by
  subst hη
  have := low_mid (co_pos t0 t1) (si_pos t0 t1) (si_le t0 t1) (η := η) (by rw [half_d t0 t1]; exact h)
  have k := mul_le_mul_of_nonneg_right this (E_pos t0 t1 hE).le
  rw [add_mul, ncE t0 t1 hE] at k; exact k

omit hE in
theorem hd_bd : t * (1 + t) / (1 + t ^ 2) ≤ 1 / 50 := by
  rw [div_le_iff₀ (by positivity)]; nlinarith [tsq t0 t1]

/-- Mid case, the row above the centre row by `1/2`. -/
theorem lM' {η e : ℝ} (hη : η = 1 / 2 - e) (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) :
    1 / 2 * E + (1 / 2 - e) * (1 + t ^ 2) ^ 2 - t ^ 3 * (1 + t ^ 2) ≤ low (co t) (si t) η * E := by
  subst hη
  have P := pP t0 t1
  have E0 := E_pos t0 t1 hE
  rcases le_total (1 / 2 - e) (1 / 2 - t * (1 + t) / (1 + t ^ 2)) with h | h
  · have := lM t0 t1 hE rfl h
    have : 0 ≤ t ^ 3 * (1 + t ^ 2) := by positivity
    linarith
  · have k := low_mid' (co_pos t0 t1) (si_pos t0 t1) (si_le t0 t1) (η := 1 / 2 - e) (by rw [half_d t0 t1]; exact h)
      (by rw [half_w t0 t1]; have := (hh_bd t0 t1).1; have e0' : 0 < h0 t := this; linarith)
    have k := mul_le_mul_of_nonneg_right k E0.le
    rw [sub_mul, add_mul, ncE t0 t1 hE, half_d t0 t1] at k
    obtain ⟨w, hw⟩ : ∃ w, w = 1 / 2 - e - (1 / 2 - t * (1 + t) / (1 + t ^ 2)) := ⟨_, rfl⟩
    rw [← hw] at k
    have w0 : 0 ≤ w := by rw [hw]; linarith
    have w1 : w ≤ 2 * t ^ 2 / (1 + t ^ 2) := by
      have : 2 * t ^ 2 / (1 + t ^ 2) = t * (1 + t) / (1 + t ^ 2) - t * (1 - t) / (1 + t ^ 2) := by field_simp; ring
      rw [this, hw]; unfold h0 at e0; linarith
    have w2 : w ^ 2 ≤ (2 * t ^ 2 / (1 + t ^ 2)) ^ 2 := pow_le_pow_left₀ w0 w1 2
    have c : w ^ 2 / (2 * si t * co t) * E ≤ t ^ 3 * (1 + t ^ 2) := by
      have : 0 < 2 * si t * co t := by have := co_pos t0 t1; have := si_pos t0 t1; positivity
      calc _ ≤ (2 * t ^ 2 / (1 + t ^ 2)) ^ 2 / (2 * si t * co t) * E := by gcongr
        _ = t ^ 3 * (1 + t ^ 2) := by rw [hE]; unfold si co; field_simp
    linarith

variable {q : ℝ} (q0 : t ≤ q) (q1 : q ≤ 1)

theorem offE : off t q * (1 + t ^ 2) ^ 2 = t * (2 * q - 1 - t) * (1 + t ^ 2) := by unfold off; field_simp

include q0 q1
theorem lNM {η u : ℝ} (hη : η = u - off t q) (hu : u ≤ 1 / 4) : 1 / 2 * E + u * (1 + t ^ 2) ^ 2 - t * (2 * q - 1 - t) * (1 + t ^ 2) ≤ low (co t) (si t) η * E := by
  have := lM t0 t1 hE hη (by have := abs_le.1 (pos_o t0 t1 q0 q1); have := hd_bd t0 t1; linarith)
  rw [sub_mul, offE t0 t1 hE] at this; linarith

theorem lNT {η : ℝ} (hη : η = 1 / 2 - off t q) : E - t * (q - t) ^ 2 * (1 + t ^ 2) ≤ low (co t) (si t) η * E := by
  subst hη
  have P := pP t0 t1
  obtain ⟨a, b⟩ := off_bd t0 t1 q0 q1
  rw [low_top (co_pos t0 t1) (si_pos t0 t1) (si_le t0 t1) (by
    rw [half_d t0 t1]
    have : t * (1 - t) / (1 + t ^ 2) ≤ t * (1 + t) / (1 + t ^ 2) := by gcongr; nlinarith
    linarith) (by rw [half_w t0 t1]; linarith), half_w t0 t1]
  refine le_of_eq ?_
  rw [hE]; unfold off si co; field_simp; ring

theorem lNB {η : ℝ} (hη : η = -(1 / 2) - off t q) : t * (1 - q) ^ 2 * (1 + t ^ 2) ≤ low (co t) (si t) η * E := by
  subst hη
  have P := pP t0 t1
  obtain ⟨a, b⟩ := off_bd t0 t1 q0 q1
  rw [low_bot (co_pos t0 t1) (si_pos t0 t1) (si_le t0 t1) (by rw [half_w t0 t1]; linarith) (by
    rw [half_d t0 t1]
    have : t * (1 - t) / (1 + t ^ 2) ≤ t * (1 + t) / (1 + t ^ 2) := by gcongr; nlinarith
    linarith), half_w t0 t1]
  refine le_of_eq ?_
  rw [hE]; unfold off si co; field_simp; ring

/-! ### Integer lines -/

theorem line_nE {j : ℕ} (hj : j < 39) {Y r R : ℝ} (hY : Y = ((j + 1 : ℕ) : ℝ) / 4 + r) (h0 : -(1 / 4) ≤ r) (h1 : r ≤ 1 / 4) (hR : r * E = R) {s a b : ℕ}
    (hs : ∑ m ∈ Finset.range (j + 1), linv m = s) (ha : linv j = a) (hb : linv (j + 1) = b) :
    (0 ≤ R ∧ cu linv Y * E = s / 4 * E + b * R) ∨ (R ≤ 0 ∧ cu linv Y * E = s / 4 * E + a * R) := by
  have E0 := E_pos t0 t1 hE
  have L : La (j + 1) = (s : ℝ) / 4 := by unfold La; rw [← hs]; push_cast; rfl
  subst hY ha hb hR
  rcases line_near hj h0 h1 with ⟨a, b⟩ | ⟨a, b⟩
  · exact .inl ⟨mul_nonneg a E0.le, by rw [b, L]; ring⟩
  · exact .inr ⟨mul_nonpos_of_nonpos_of_nonneg a E0.le, by rw [b, L]; ring⟩

/-- One line, near case. -/
theorem vN1 {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) {d : ℝ} (hd : -(1 / 2) ≤ d ∧ d ≤ 1 / 2) {s a b s' a' b' : ℕ}
    (hs : ∑ m ∈ Finset.range (β + 2), linv m = s) (ha : linv (β + 1) = a) (hb : linv (β + 2) = b)
    (hs' : ∑ m ∈ Finset.range (β - 2), linv m = s') (ha' : linv (β - 3) = a') (hb' : linv (β - 2) = b') :
    let R := t * (2 * q - 1 - t) * (1 - t ^ 2) + 2 * d * t * (1 + t ^ 2) + t ^ 2 * (1 + t ^ 2)
    let R' := t * (2 * q - 1 - t) * (1 - t ^ 2) + 2 * d * t * (1 + t ^ 2) - t ^ 2 * (1 + t ^ 2)
    ∃ U U', V1 t (β / 4 + off t q) d * E = U - U' ∧ ((0 ≤ R ∧ U = s / 4 * E + b * R) ∨ (R ≤ 0 ∧ U = s / 4 * E + a * R)) ∧
      ((0 ≤ R' ∧ U' = s' / 4 * E + b' * R') ∨ (R' ≤ 0 ∧ U' = s' / 4 * E + a' * R')) := by
  intro R R'
  have P := pP t0 t1
  have T := ta_bd t0 t1
  have o := abs_le.1 (pos_o t0 t1 q0 q1)
  have k := kp t0 t1
  have dt : |d * ta t| ≤ 1 / 62 := by
    rw [abs_mul, abs_of_pos T.1]
    exact (mul_le_mul (abs_le.2 hd) T.2 T.1.le (by norm_num)).trans (by norm_num)
  have dt := abs_le.1 dt
  refine ⟨cu linv (β / 4 + off t q + d * ta t + hc t) * E, cu linv (β / 4 + off t q + d * ta t - hc t) * E, by unfold V1; ring, ?_, ?_⟩
  · refine line_nE t0 t1 hE q0 q1 (j := β + 1) (by omega) (r := off t q + d * ta t + t ^ 2 / (1 - t ^ 2)) ?_ (by linarith) (by linarith) ?_ hs ha hb
    · rw [hc_eq t0 t1]; push_cast; ring
    · rw [hE]; simp only [R]; unfold off ta; field_simp
  · obtain ⟨m, rfl⟩ : ∃ m, β = m + 3 := ⟨β - 3, by omega⟩
    refine line_nE t0 t1 hE q0 q1 (j := m) (by omega) (r := off t q + d * ta t - t ^ 2 / (1 - t ^ 2)) ?_ (by linarith) (by linarith) ?_ hs' ha' hb'
    · rw [hc_eq t0 t1]; push_cast; ring
    · rw [hE]; simp only [R']; unfold off ta; field_simp

/-- Two lines, near case. -/
theorem vN2 {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) {s a b s' a' b' : ℕ}
    (hs : ∑ m ∈ Finset.range (β + 2), linv m = s) (ha : linv (β + 1) = a) (hb : linv (β + 2) = b)
    (hs' : ∑ m ∈ Finset.range (β - 2), linv m = s') (ha' : linv (β - 3) = a') (hb' : linv (β - 2) = b') :
    let R := t * (2 * q - 1 - t) * (1 - t ^ 2) + t * (3 * t - 1) * (1 + t ^ 2)
    let R' := t * (2 * q - 1 - t) * (1 - t ^ 2) - t * (3 * t - 1) * (1 + t ^ 2)
    ∃ U U', V2 t (β / 4 + off t q) * E = U - U' ∧ ((0 ≤ R ∧ U = s / 4 * E + b * R) ∨ (R ≤ 0 ∧ U = s / 4 * E + a * R)) ∧
      ((0 ≤ R' ∧ U' = s' / 4 * E + b' * R') ∨ (R' ≤ 0 ∧ U' = s' / 4 * E + a' * R')) := by
  intro R R'
  have P := pP t0 t1
  have o := abs_le.1 (pos_o t0 t1 q0 q1)
  have ts := tsq t0 t1
  have g : -(1 / 32) ≤ t * (3 * t - 1) / (1 - t ^ 2) ∧ t * (3 * t - 1) / (1 - t ^ 2) ≤ 0 :=
    ⟨by rw [le_div_iff₀ P]; nlinarith, div_nonpos_of_nonpos_of_nonneg (by nlinarith) P.le⟩
  refine ⟨cu linv (β / 4 + off t q + t * (3 * t - 1) / (1 - t ^ 2) + 1 / 2) * E, cu linv (β / 4 + off t q - t * (3 * t - 1) / (1 - t ^ 2) - 1 / 2) * E, by unfold V2; ring, ?_, ?_⟩
  · refine line_nE t0 t1 hE q0 q1 (j := β + 1) (by omega) (r := off t q + t * (3 * t - 1) / (1 - t ^ 2)) ?_ (by linarith) (by linarith) ?_ hs ha hb
    · push_cast; ring
    · rw [hE]; simp only [R]; unfold off; field_simp
  · obtain ⟨m, rfl⟩ : ∃ m, β = m + 3 := ⟨β - 3, by omega⟩
    refine line_nE t0 t1 hE q0 q1 (j := m) (by omega) (r := off t q - t * (3 * t - 1) / (1 - t ^ 2)) ?_ (by linarith) (by linarith) ?_ hs' ha' hb'
    · push_cast; ring
    · rw [hE]; simp only [R']; unfold off; field_simp
end

section
variable {t E : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (hE : E = (1 + t ^ 2) * (1 - t ^ 2))
include t0 t1 hE

theorem line_mE {j : ℕ} (hj : j < 38) {Y r R : ℝ} (hY : Y = ((j + 1 : ℕ) : ℝ) / 4 + r) (h0 : -(21 / 10 * t ^ 2) ≤ r) (h1 : r ≤ 1 / 4 + 21 / 10 * t ^ 2) (hR : r * E = R) {s a b c u w : ℕ}
    (hs : ∑ m ∈ Finset.range (j + 1), linv m = s) (ha : linv j = a) (hb : linv (j + 1) = b) (hc : linv (j + 2) = c)
    (hu : (b - a) + (c - b) = u) (hw : (a - b) + (b - c) = w) :
    cu linv Y * E ≤ s / 4 * E + b * R + 21 / 10 * t ^ 2 * u * E ∧ s / 4 * E + b * R - 21 / 10 * t ^ 2 * w * E ≤ cu linv Y * E := by
  have E0 := E_pos t0 t1 hE
  have ts := tsq t0 t1
  have L : La (j + 1) = (s : ℝ) / 4 := by unfold La; rw [← hs]; push_cast; rfl
  have k : ∀ m n : ℕ, (m : ℝ) - n ≤ ((m - n : ℕ) : ℝ) := fun m n => by
    rcases le_total n m with h | h
    · rw [Nat.cast_sub h]
    · rw [Nat.sub_eq_zero_of_le h]; have : (m : ℝ) ≤ n := by exact_mod_cast h
      push_cast; linarith
  obtain ⟨A, B⟩ := line_mid hj (r := r) (ε := 21 / 10 * t ^ 2) (by positivity) (by linarith) h0 h1 (u := ((b - a : ℕ) : ℝ)) (u' := ((c - b : ℕ) : ℝ)) (w := ((a - b : ℕ) : ℝ)) (w' := ((b - c : ℕ) : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by rw [ha, hb]; exact k _ _) (by rw [hc, hb]; exact k _ _) (by rw [ha, hb]; exact k _ _) (by rw [hc, hb]; exact k _ _)
  rw [← hY, L, hb] at A B
  rw [← Nat.cast_add, hu] at A
  rw [← Nat.cast_add, hw] at B
  have A := mul_le_mul_of_nonneg_right A E0.le
  have B := mul_le_mul_of_nonneg_right B E0.le
  rw [← hR]
  constructor
  · refine A.trans (le_of_eq ?_); ring
  · refine le_trans (le_of_eq ?_) B; ring

/-- One line, mid case. -/
theorem vM1 {e d : ℝ} (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) (hd : -(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t) {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) {s a b c s' a' b' c' u w : ℕ}
    (hs : ∑ m ∈ Finset.range (β + 2), linv m = s) (ha : linv (β + 1) = a) (hb : linv (β + 2) = b) (hk : linv (β + 3) = c)
    (hs' : ∑ m ∈ Finset.range (β - 2), linv m = s') (ha' : linv (β - 3) = a') (hb' : linv (β - 2) = b') (hc' : linv (β - 1) = c')
    (hu : (b - a) + (c - b) = u) (hw : (a' - b') + (b' - c') = w) :
    V1 t (β / 4 + e) d * E ≤ (s / 4 * E + b * (e * E + 2 * d * t * (1 + t ^ 2) + t ^ 2 * (1 + t ^ 2)) + 21 / 10 * t ^ 2 * u * E) -
      (s' / 4 * E + b' * (e * E + 2 * d * t * (1 + t ^ 2) - t ^ 2 * (1 + t ^ 2)) - 21 / 10 * t ^ 2 * w * E) := by
  have P := pP t0 t1
  have T := ta_bd t0 t1
  have k := kp t0 t1
  have ts := tsq t0 t1
  have lo1 : -((1 / 2 - h0 t) * ta t) ≤ d * ta t := by nlinarith [hd.1, T.1]
  have up1 : d * ta t ≤ (1 / 2 - h0 t) * ta t := by nlinarith [hd.2, T.1]
  have id : h0 t - (1 / 2 - h0 t) * ta t - t ^ 2 / (1 - t ^ 2) = -(4 * t ^ 3 / ((1 + t ^ 2) * (1 - t ^ 2))) := by unfold h0 ta; field_simp; ring
  have sm : 4 * t ^ 3 / ((1 + t ^ 2) * (1 - t ^ 2)) ≤ 21 / 10 * t ^ 2 := by
    rw [div_le_iff₀ (mul_pos (by positivity) P)]
    have : (99 / 100 : ℝ) ≤ (1 + t ^ 2) * (1 - t ^ 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this (show 0 ≤ 21 / 10 * t ^ 2 by positivity)]
  have A := line_mE t0 t1 hE (j := β + 1) (by omega) (Y := β / 4 + e + d * ta t + hc t) (r := e + d * ta t + t ^ 2 / (1 - t ^ 2)) (by rw [hc_eq t0 t1]; push_cast; ring) (by linarith) (by linarith) rfl hs ha hb hk hu rfl
  obtain ⟨m, rfl⟩ : ∃ m, β = m + 3 := ⟨β - 3, by omega⟩
  have B := line_mE t0 t1 hE (j := m) (by omega) (Y := ((m + 3 : ℕ) : ℝ) / 4 + e + d * ta t - hc t) (r := e + d * ta t - t ^ 2 / (1 - t ^ 2)) (by rw [hc_eq t0 t1]; push_cast; ring) (by linarith) (by linarith) rfl hs' ha' hb' hc' rfl hw
  have r1 : (e + d * ta t + t ^ 2 / (1 - t ^ 2)) * E = e * E + 2 * d * t * (1 + t ^ 2) + t ^ 2 * (1 + t ^ 2) := by rw [hE]; unfold ta; field_simp
  have r2 : (e + d * ta t - t ^ 2 / (1 - t ^ 2)) * E = e * E + 2 * d * t * (1 + t ^ 2) - t ^ 2 * (1 + t ^ 2) := by rw [hE]; unfold ta; field_simp
  rw [r1] at A
  rw [r2] at B
  unfold V1; rw [sub_mul]; linarith [A.1, B.2]

/-- Two lines, mid case. -/
theorem vM2 {e : ℝ} (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) {β : ℕ} (hβ : 4 ≤ β) (hβ' : β ≤ 20) {s a b c s' a' b' c' u w : ℕ}
    (hs : ∑ m ∈ Finset.range (β + 2), linv m = s) (ha : linv (β + 1) = a) (hb : linv (β + 2) = b) (hk : linv (β + 3) = c)
    (hs' : ∑ m ∈ Finset.range (β - 2), linv m = s') (ha' : linv (β - 3) = a') (hb' : linv (β - 2) = b') (hc' : linv (β - 1) = c')
    (hu : (b - a) + (c - b) = u) (hw : (a' - b') + (b' - c') = w) :
    V2 t (β / 4 + e) * E ≤ (s / 4 * E + b * (e * E + t * (3 * t - 1) * (1 + t ^ 2)) + 21 / 10 * t ^ 2 * u * E) -
      (s' / 4 * E + b' * (e * E - t * (3 * t - 1) * (1 + t ^ 2)) - 21 / 10 * t ^ 2 * w * E) := by
  have P := pP t0 t1
  have ts := tsq t0 t1
  have id : h0 t + t * (3 * t - 1) / (1 - t ^ 2) = 2 * t ^ 2 * (1 - t + 2 * t ^ 2) / ((1 + t ^ 2) * (1 - t ^ 2)) := by
    unfold h0; field_simp; ring
  have nn : 0 ≤ 2 * t ^ 2 * (1 - t + 2 * t ^ 2) / ((1 + t ^ 2) * (1 - t ^ 2)) := div_nonneg (mul_nonneg (by positivity) (by nlinarith)) (by positivity)
  have g2 : t * (3 * t - 1) / (1 - t ^ 2) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith) P.le
  have hh : 0 < h0 t := (hh_bd t0 t1).1
  have A := line_mE t0 t1 hE (j := β + 1) (by omega) (Y := β / 4 + e + t * (3 * t - 1) / (1 - t ^ 2) + 1 / 2) (r := e + t * (3 * t - 1) / (1 - t ^ 2)) (by push_cast; ring) (by linarith) (by linarith) rfl hs ha hb hk hu rfl
  obtain ⟨m, rfl⟩ : ∃ m, β = m + 3 := ⟨β - 3, by omega⟩
  have B := line_mE t0 t1 hE (j := m) (by omega) (Y := ((m + 3 : ℕ) : ℝ) / 4 + e - t * (3 * t - 1) / (1 - t ^ 2) - 1 / 2) (r := e - t * (3 * t - 1) / (1 - t ^ 2)) (by push_cast; ring) (by linarith) (by linarith) rfl hs' ha' hb' hc' rfl hw
  have r1 : t * (3 * t - 1) / (1 - t ^ 2) * E = t * (3 * t - 1) * (1 + t ^ 2) := by rw [hE]; field_simp
  rw [add_mul, r1] at A
  rw [sub_mul, r1] at B
  unfold V2; rw [sub_mul]; linarith [A.1, B.2]

/-- From the polynomial bound to the mass. -/
theorem finish {m : ENNReal} {M : ℝ} (h : m ≤ ENNReal.ofReal (M / 10000)) (hM : M * E ≤ 10000 * E) : m ≤ 1 := by
  have : M ≤ 10000 := le_of_mul_le_mul_right hM (E_pos t0 t1 hE)
  refine h.trans ?_
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by rw [div_le_one (by norm_num)]; exact this)
end

/-- An affine function is `≤ 0` between two points where it is; the points are given times `σ`. -/
theorem aff_end {f0 f1 d σ L H : ℝ} (hσ : 0 < σ) (h1 : L ≤ d * σ) (h2 : d * σ ≤ H) (A : f0 * σ + f1 * L ≤ 0) (B : f0 * σ + f1 * H ≤ 0) : f0 + f1 * d ≤ 0 := by
  have : (f0 + f1 * d) * σ ≤ 0 := by
    rcases le_total 0 f1 with h | h
    · nlinarith [mul_le_mul_of_nonneg_left h2 h]
    · nlinarith [mul_le_mul_of_nonpos_left h1 h]
  exact nonpos_of_mul_nonpos_left this hσ

end SquareCover.Sound
