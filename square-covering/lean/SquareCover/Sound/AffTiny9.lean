import SquareCover.Sound.AffGlued
import SquareCover.Sound.AffTinyC4
import SquareCover.Sound.AffTinyC5
import SquareCover.Sound.AffTinyC6
import SquareCover.Sound.AffTinyC7
import SquareCover.Sound.AffTinyC8
import SquareCover.Sound.AffTinyC9
import SquareCover.Sound.AffTinyC10
import SquareCover.Sound.AffTinyC11
import SquareCover.Sound.AffTinyC12
import SquareCover.Sound.AffTinyC13
import SquareCover.Sound.AffTinyC14
import SquareCover.Sound.AffTinyC15
import SquareCover.Sound.AffTinyC16
import SquareCover.Sound.AffTinyC17
import SquareCover.Sound.AffTinyC18
import SquareCover.Sound.AffTinyC19
import SquareCover.Sound.AffTinyC20

/-! Tiny tilts on a side, part 9: **every unit square with `0 ≤ tan (θ/2) ≤ 1/64` has mass at most 1 in the side model.** -/

namespace SquareCover.Sound

open MeasureTheory Set Real

theorem near1_all {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {β : ℕ} (h4 : 4 ≤ β) (h20 : β ≤ 20) {q d : ℝ} (q0 : t ≤ q) (q1 : q ≤ 1) (hd : -(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t) :
    sideM.win.measure 10000 (openSq 1 (11 / 4 - d, (β : ℝ) / 4 + off t q) (co t) (si t)) ≤ 1 := by
  interval_cases β
  exacts [near1_4 t0 t1 q0 q1 hd, near1_5 t0 t1 q0 q1 hd, near1_6 t0 t1 q0 q1 hd, near1_7 t0 t1 q0 q1 hd, near1_8 t0 t1 q0 q1 hd, near1_9 t0 t1 q0 q1 hd,
    near1_10 t0 t1 q0 q1 hd, near1_11 t0 t1 q0 q1 hd, near1_12 t0 t1 q0 q1 hd, near1_13 t0 t1 q0 q1 hd, near1_14 t0 t1 q0 q1 hd, near1_15 t0 t1 q0 q1 hd,
    near1_16 t0 t1 q0 q1 hd, near1_17 t0 t1 q0 q1 hd, near1_18 t0 t1 q0 q1 hd, near1_19 t0 t1 q0 q1 hd, near1_20 t0 t1 q0 q1 hd]

theorem near2_all {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {β : ℕ} (h4 : 4 ≤ β) (h20 : β ≤ 20) {q d : ℝ} (q0 : t ≤ q) (q1 : q ≤ 1) (hd : -h0 t ≤ d ∧ d ≤ h0 t) :
    sideM.win.measure 10000 (openSq 1 (13 / 4 - d, (β : ℝ) / 4 + off t q) (co t) (si t)) ≤ 1 := by
  interval_cases β
  exacts [near2_4 t0 t1 q0 q1 hd, near2_5 t0 t1 q0 q1 hd, near2_6 t0 t1 q0 q1 hd, near2_7 t0 t1 q0 q1 hd, near2_8 t0 t1 q0 q1 hd, near2_9 t0 t1 q0 q1 hd,
    near2_10 t0 t1 q0 q1 hd, near2_11 t0 t1 q0 q1 hd, near2_12 t0 t1 q0 q1 hd, near2_13 t0 t1 q0 q1 hd, near2_14 t0 t1 q0 q1 hd, near2_15 t0 t1 q0 q1 hd,
    near2_16 t0 t1 q0 q1 hd, near2_17 t0 t1 q0 q1 hd, near2_18 t0 t1 q0 q1 hd, near2_19 t0 t1 q0 q1 hd, near2_20 t0 t1 q0 q1 hd]

theorem mid1_all {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {β : ℕ} (h4 : 4 ≤ β) (h20 : β ≤ 20) {e d : ℝ} (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) (hd : -(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t) :
    sideM.win.measure 10000 (openSq 1 (11 / 4 - d, (β : ℝ) / 4 + e) (co t) (si t)) ≤ 1 := by
  interval_cases β
  exacts [mid1_4 t0 t1 e0 e1 hd, mid1_5 t0 t1 e0 e1 hd, mid1_6 t0 t1 e0 e1 hd, mid1_7 t0 t1 e0 e1 hd, mid1_8 t0 t1 e0 e1 hd, mid1_9 t0 t1 e0 e1 hd,
    mid1_10 t0 t1 e0 e1 hd, mid1_11 t0 t1 e0 e1 hd, mid1_12 t0 t1 e0 e1 hd, mid1_13 t0 t1 e0 e1 hd, mid1_14 t0 t1 e0 e1 hd, mid1_15 t0 t1 e0 e1 hd,
    mid1_16 t0 t1 e0 e1 hd, mid1_17 t0 t1 e0 e1 hd, mid1_18 t0 t1 e0 e1 hd, mid1_19 t0 t1 e0 e1 hd, mid1_20 t0 t1 e0 e1 hd]

theorem mid2_all {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {β : ℕ} (h4 : 4 ≤ β) (h20 : β ≤ 20) {e d : ℝ} (e0 : h0 t ≤ e) (e1 : e ≤ 1 / 4 - h0 t) (hd : -h0 t ≤ d ∧ d ≤ h0 t) :
    sideM.win.measure 10000 (openSq 1 (13 / 4 - d, (β : ℝ) / 4 + e) (co t) (si t)) ≤ 1 := by
  interval_cases β
  exacts [mid2_4 t0 t1 e0 e1 hd, mid2_5 t0 t1 e0 e1 hd, mid2_6 t0 t1 e0 e1 hd, mid2_7 t0 t1 e0 e1 hd, mid2_8 t0 t1 e0 e1 hd, mid2_9 t0 t1 e0 e1 hd,
    mid2_10 t0 t1 e0 e1 hd, mid2_11 t0 t1 e0 e1 hd, mid2_12 t0 t1 e0 e1 hd, mid2_13 t0 t1 e0 e1 hd, mid2_14 t0 t1 e0 e1 hd, mid2_15 t0 t1 e0 e1 hd,
    mid2_16 t0 t1 e0 e1 hd, mid2_17 t0 t1 e0 e1 hd, mid2_18 t0 t1 e0 e1 hd, mid2_19 t0 t1 e0 e1 hd, mid2_20 t0 t1 e0 e1 hd]

/-- Positive tilts, centre heights covered by the cases (window coordinates `y = 1, …, 21/4 - h`). -/
theorem tiny_band {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {y d : ℝ} (hy : 1 - h0 t ≤ y ∧ y ≤ 21 / 4 - h0 t) :
    ((-(1 / 2) + h0 t ≤ d ∧ d ≤ 1 / 2 - h0 t) → sideM.win.measure 10000 (openSq 1 (11 / 4 - d, y) (co t) (si t)) ≤ 1) ∧
    ((-h0 t ≤ d ∧ d ≤ h0 t) → sideM.win.measure 10000 (openSq 1 (13 / 4 - d, y) (co t) (si t)) ≤ 1) := by
  have hh : 0 < h0 t ∧ h0 t ≤ t := hh_bd t0 t1
  -- the quarter below `y + h`
  have g0 : 0 ≤ 4 * (y + h0 t) := by linarith [hy.1]
  have f1 := Nat.floor_le g0
  have f2 := Nat.lt_floor_add_one (4 * (y + h0 t))
  obtain ⟨β, hβ⟩ : ∃ β, β = ⌊4 * (y + h0 t)⌋₊ := ⟨_, rfl⟩
  rw [← hβ] at f1 f2
  have b4 : 4 ≤ β := by rw [hβ]; exact Nat.le_floor (by push_cast; linarith [hy.1])
  rcases lt_or_ge β 21 with b20 | b21
  · have b20 : β ≤ 20 := by omega
    rcases le_total (y - β / 4) (h0 t) with c | c
    · -- near
      have sg : (0 : ℝ) < 1 + t ^ 2 := by positivity
      obtain ⟨q, hq⟩ : ∃ q, q = ((y - β / 4) * (1 + t ^ 2) / t + 1 + t) / 2 := ⟨_, rfl⟩
      have ey : y = β / 4 + off t q := by rw [hq]; unfold off; field_simp; ring
      have k1 : -(1 - t) ≤ (y - β / 4) * (1 + t ^ 2) / t := by
        rw [le_div_iff₀ t0]
        have : -h0 t * (1 + t ^ 2) ≤ (y - β / 4) * (1 + t ^ 2) := mul_le_mul_of_nonneg_right (by linarith) sg.le
        have e : h0 t * (1 + t ^ 2) = t * (1 - t) := by unfold h0; field_simp
        linarith
      have k2 : (y - β / 4) * (1 + t ^ 2) / t ≤ 1 - t := by
        rw [div_le_iff₀ t0]
        have : (y - β / 4) * (1 + t ^ 2) ≤ h0 t * (1 + t ^ 2) := mul_le_mul_of_nonneg_right c sg.le
        have e : h0 t * (1 + t ^ 2) = t * (1 - t) := by unfold h0; field_simp
        linarith
      rw [ey]
      exact ⟨near1_all t0 t1 b4 b20 (by rw [hq]; linarith) (by rw [hq]; linarith), near2_all t0 t1 b4 b20 (by rw [hq]; linarith) (by rw [hq]; linarith)⟩
    · have ey : y = β / 4 + (y - β / 4) := by ring
      rw [ey]
      exact ⟨mid1_all t0 t1 b4 b20 c (by linarith), mid2_all t0 t1 b4 b20 c (by linarith)⟩
  · -- the end of the range
    have : (21 : ℝ) ≤ β := by exact_mod_cast b21
    have ey : y = ((20 : ℕ) : ℝ) / 4 + (y - 5) := by push_cast; ring
    have : y = 21 / 4 - h0 t := by linarith [hy.2]
    rw [ey]
    have hh2 : h0 t ≤ 1 / 64 := hh.2.trans t1
    exact ⟨mid1_all t0 t1 (by norm_num) le_rfl (by linarith) (by linarith), mid2_all t0 t1 (by norm_num) le_rfl (by linarith) (by linarith)⟩

theorem trig_eq (t : ℝ) : cos (ang t) = co t ∧ sin (ang t) = si t := ⟨by rw [cos_ang]; rfl, by rw [sin_ang]; rfl⟩

/-- Below the side there is no mass. -/
theorem side_below {z : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (h : ∀ p ∈ openSq 1 z c s, p.2 < 0) : sideM.measure 10000 (openSq 1 z c s) = 0 := by
  have : sideM.measure 10000 (openSq 1 z c s) = (⟨fun _ _ => 0, fun _ _ => 0, fun _ _ => 0⟩ : PM).measure 10000 (openSq 1 z c s) := by
    refine mass_congr 0 0 (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => by simp) (fun a b x _ y hy hq => ?_) (fun a b y hy hq => ?_) fun a b x _ hq => ?_
    · have : (b : ℝ) < 0 := by have := h _ hq; have := hy.1; simp only at *; linarith
      have : b < 0 := by exact_mod_cast this
      show (if 0 ≤ b then _ else 0) = 0; rw [ite_eq_right (by omega)]
    · have : (b : ℝ) < 0 := by have := h _ hq; have := hy.1; simp only at *; linarith
      have : b < 0 := by exact_mod_cast this
      show (if a % 4 = 0 ∧ 0 ≤ b then _ else 0) = 0; rw [ite_eq_right (by omega)]
    · have : (a : ℝ) < 0 := by have := h _ hq; simp only at *; linarith
      have : a < 0 := by exact_mod_cast this
      show (if 0 ≤ a then _ else 0) = 0; rw [ite_eq_right (by omega)]
  rw [this, PM.measure_apply _ _ (measurable_openSq _ _ _)]; simp

/-- High above the side the mass does not depend on the height. -/
theorem side_down {z : ℝ × ℝ} {c s : ℝ} (n : ℕ) (h1 : c ^ 2 + s ^ 2 = 1) (h : 4 + (n : ℝ) ≤ z.2) :
    sideM.measure 10000 (openSq 1 z c s) = sideM.measure 10000 (openSq 1 (z.1, z.2 - n) c s) := by
  have low : ∀ p ∈ openSq 1 z c s, 13 / 4 + (n : ℝ) < p.2 := fun p hp => by
    have := sq_reach h1 hp
    by_contra g; push Not at g; nlinarith [sq_nonneg (p.1 - z.1)]
  refine mass_congr 0 (-(4 * n)) (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => ?_) (fun a b x _ y hy hq => ?_) (fun a b y hy hq => ?_) fun a b x _ hq => ?_
  · have e1 : uc (z.1, z.2 - n) c s (x + ((0 : ℤ) : ℝ) / 4, y + ((-(4 * n) : ℤ) : ℝ) / 4) = uc z c s (x, y) := by unfold uc; push_cast; ring
    have e2 : vc (z.1, z.2 - n) c s (x + ((0 : ℤ) : ℝ) / 4, y + ((-(4 * n) : ℤ) : ℝ) / 4) = vc z c s (x, y) := by unfold vc; push_cast; ring
    simp only [openSq, mem_ofPred_eq, e1, e2]
  · have : ((4 * n + 12 : ℤ) : ℝ) < b := by have := low _ hq; have := hy.2; push_cast; simp only at *; linarith
    have hb : 4 * (n : ℤ) + 12 < b := by exact_mod_cast this
    show (if 0 ≤ b then sr b.toNat else 0) = if 0 ≤ b + -(4 * n) then sr (b + -(4 * n)).toNat else 0
    rw [ite_eq_left (by omega), ite_eq_left (by omega), sr_top (by omega), sr_top (by omega)]
  · have : ((4 * n + 12 : ℤ) : ℝ) < b := by have := low _ hq; have := hy.2; push_cast; simp only at *; linarith
    have hb : 4 * (n : ℤ) + 12 < b := by exact_mod_cast this
    show (if a % 4 = 0 ∧ 0 ≤ b then sv b.toNat else 0) = if (a + 0) % 4 = 0 ∧ 0 ≤ b + -(4 * n) then sv (b + -(4 * n)).toNat else 0
    rw [sv_top (by omega), sv_top (by omega)]; simp
  · have : ((4 * n + 12 : ℤ) : ℝ) < a := by have := low _ hq; push_cast; simp only at *; linarith
    have ha : 4 * (n : ℤ) + 12 < a := by exact_mod_cast this
    show (if 0 ≤ a then sh a.toNat (b % 4).toNat else 0) = if 0 ≤ a + -(4 * n) then sh (a + -(4 * n)).toNat ((b + 0) % 4).toNat else 0
    rw [sh_top _ (show 12 ≤ a.toNat by omega), sh_top _ (show 12 ≤ (a + -(4 * n)).toNat by omega)]; simp

/-- Squares above the layer, in the window. -/
theorem side_top {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) {z : ℝ × ℝ} (hx : 1 ≤ z.1 ∧ z.1 ≤ 9) (hy : 21 / 4 - h0 t ≤ z.2 ∧ z.2 ≤ 7) :
    sideM.win.measure 10000 (openSq 1 z (co t) (si t)) ≤ 1 := by
  have hh : 0 < h0 t ∧ h0 t ≤ t := hh_bd t0 t1
  have hw : (co t + si t) / 2 = 1 / 2 + h0 t := half_w t0 t1
  have low' : ∀ p ∈ openSq 1 z (co t) (si t), 9 / 2 < p.2 ∧ p.2 < 8 := fun p hp => by
    have := abs_lt.1 (far_h t0 t1 hp).2
    constructor <;> linarith [this.1, this.2]
  have A := side_sum (co_pos t0 t1) (si_pos t0 t1) (co_si t0 t1) hx (fun a => if a < 19 then 0 else -10) (fun a => if a < 19 then 0 else 20) (fun _ => 9 / 2) (fun _ => 8) (fun a => by
      split_ifs with c
      · refine ⟨le_rfl, fun x hp => ?_⟩
        have : (a : ℝ) ≤ 18 := by exact_mod_cast (show a ≤ 18 by omega)
        have := (low' _ hp).1; simp only at this; linarith
      · refine ⟨by norm_num, fun x hp => ?_⟩
        have := abs_lt.1 (far_h t0 t1 hp).1
        simp only at this
        constructor <;> linarith [this.1, this.2, hx.1, hx.2]) (fun a => ⟨by norm_num, fun y hp => ⟨(low' _ hp).1.le, (low' _ hp).2.le⟩⟩)
  refine A.trans ?_
  rw [← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  have e1 : ∑ j ∈ Finset.range 12, (cu (rowv j) (if j + 7 < 19 then 0 else 20) - cu (rowv j) (if j + 7 < 19 then 0 else -10)) = 0 :=
    Finset.sum_eq_zero fun j hj => by
      have := Finset.mem_range.1 hj
      rw [ite_eq_left (by omega), ite_eq_left (by omega)]; exact sub_self _
  have e2 : cu linv 8 - cu linv (9 / 2) ≤ 0 := by
    have := line_slope (i := 18) (j := 40) (by norm_num) le_rfl (b := 0) (fun m h1 h2 => by
      have : ∀ m < 40, 18 ≤ m → linv m = 0 := by decide +kernel
      rw [this m h2 h1]; simp) (l := 9 / 2) (h := 8) (by norm_num) (by norm_num) (by norm_num)
    linarith
  have e3 : ∑ m ∈ Finset.range 10, (cu linv 8 - cu linv (9 / 2)) ≤ 0 := Finset.sum_nonpos fun _ _ => e2
  have l := fun η => lZ t0 t1 η
  rw [e1, div_le_one (by norm_num)]
  linarith [l (7 / 4 - z.2), l (13 / 4 - z.2), l (17 / 4 - z.2), l (18 / 4 - z.2), l (19 / 4 - z.2)]

/-- Positive tilts. -/
theorem side_pos {t : ℝ} (t0 : 0 < t) (t1 : t ≤ 1 / 64) (z : ℝ × ℝ) : sideM.measure 10000 (openSq 1 z (co t) (si t)) ≤ 1 := by
  have hh : 0 < h0 t ∧ h0 t ≤ t := hh_bd t0 t1
  have hw : (co t + si t) / 2 = 1 / 2 + h0 t := half_w t0 t1
  have h1 := co_si t0 t1
  rcases lt_or_ge z.2 (-(3 / 4)) with a | a
  · rw [side_below h1 fun p hp => by have := abs_lt.1 (far_h t0 t1 hp).2; linarith [this.2]]; exact zero_le_one
  -- centres at most 5
  have low5 : ∀ z : ℝ × ℝ, -(3 / 4) ≤ z.2 → z.2 ≤ 5 → sideM.measure 10000 (openSq 1 z (co t) (si t)) ≤ 1 := by
    intro z a b
    -- `d` = distance to the nearest integer line
    obtain ⟨d, hd⟩ : ∃ d, d = 1 / 2 - (z.1 - ⌊z.1⌋) := ⟨_, rfl⟩
    have f1 := Int.floor_le z.1
    have f2 := Int.lt_floor_add_one z.1
    -- `z.1 = ⌊z.1⌋ + 1/2 - d`, `-1/2 < d ≤ 1/2`
    have go : ∀ (n : ℤ) (X : ℝ), z.1 + n = X → -(3 / 4) ≤ X → X ≤ 23 / 4 →
        sideM.win.measure 10000 (openSq 1 (X + 7 / 4, z.2 + 7 / 4) (co t) (si t)) ≤ 1 → sideM.measure 10000 (openSq 1 z (co t) (si t)) ≤ 1 := by
      intro n X e x0 x1 H
      rw [sideM_shift n, e, win_measure sideM _ (z := (X, z.2)) h1 ⟨x0, x1⟩ ⟨a, by simp only; linarith⟩]; simp only; exact H
    rcases le_total (z.2 + 7 / 4) (21 / 4 - h0 t) with c | c
    · have T := fun d => tiny_band t0 t1 (y := z.2 + 7 / 4) (d := d) ⟨by linarith, c⟩
      -- nearest line on the left at `⌊z.1⌋`, on the right at `⌊z.1⌋ + 1`
      rcases le_total (z.1 - ⌊z.1⌋) (1 / 2 - h0 t) with g | g
      · refine go (1 - ⌊z.1⌋) (z.1 - ⌊z.1⌋ + 1) (by push_cast; ring) (by linarith) (by linarith) ?_
        have := (T (-(z.1 - ⌊z.1⌋))).1 ⟨by linarith, by linarith⟩
        rwa [show 11 / 4 - -(z.1 - (⌊z.1⌋ : ℝ)) = z.1 - ⌊z.1⌋ + 1 + 7 / 4 by ring] at this
      rcases le_total (z.1 - ⌊z.1⌋) (1 / 2 + h0 t) with g' | g'
      · refine go (1 - ⌊z.1⌋) (z.1 - ⌊z.1⌋ + 1) (by push_cast; ring) (by linarith) (by linarith) ?_
        have := (T (1 / 2 - (z.1 - ⌊z.1⌋))).2 ⟨by linarith, by linarith⟩
        rwa [show 13 / 4 - (1 / 2 - (z.1 - (⌊z.1⌋ : ℝ))) = z.1 - ⌊z.1⌋ + 1 + 7 / 4 by ring] at this
      · refine go (-⌊z.1⌋) (z.1 - ⌊z.1⌋) (by push_cast; ring) (by linarith) (by linarith) ?_
        have := (T (1 - (z.1 - ⌊z.1⌋))).1 ⟨by linarith, by linarith⟩
        rwa [show 11 / 4 - (1 - (z.1 - (⌊z.1⌋ : ℝ))) = z.1 - ⌊z.1⌋ + 7 / 4 by ring] at this
    · exact go (-⌊z.1⌋) (z.1 - ⌊z.1⌋) (by push_cast; ring) (by linarith) (by linarith)
        (side_top t0 t1 ⟨by simp only; linarith, by simp only; linarith⟩ ⟨c, by simp only; linarith⟩)
  rcases le_total z.2 5 with b | b
  · exact low5 z a b
  · have g0 : 0 ≤ z.2 - 4 := by linarith
    have f1 := Nat.floor_le g0
    have f2 := Nat.lt_floor_add_one (z.2 - 4)
    rw [side_down ⌊z.2 - 4⌋₊ h1 (by linarith)]
    exact low5 _ (by simp only; linarith) (by simp only; linarith)

/-- **Section T: tiny tilts on a side.** -/
theorem side_tiny : SideTiny := by
  intro τ h0 h1 z
  obtain ⟨e1, e2⟩ := trig_eq (τ / 2 ^ 20)
  rw [e1, e2]
  rcases h0.eq_or_lt with h | h
  · -- axis-parallel squares: exhaust by smaller squares, which lie in squares of small positive tilt
    subst h
    have c0 : co ((0 : ℝ) / 2 ^ 20) = 1 := by unfold co; norm_num
    have s0 : si ((0 : ℝ) / 2 ^ 20) = 0 := by unfold si; norm_num
    rw [c0, s0]
    have un : openSq 1 z 1 0 = ⋃ n : ℕ, {p : ℝ × ℝ | |p.1 - z.1| < 1 / 2 - 1 / (n + 1) ∧ |p.2 - z.2| < 1 / 2 - 1 / (n + 1)} := by
      ext p
      have u : uc z 1 0 p = p.1 - z.1 := by unfold uc; ring
      have v : vc z 1 0 p = p.2 - z.2 := by unfold vc; ring
      simp only [openSq, mem_ofPred_eq, mem_iUnion, u, v]
      constructor
      · rintro ⟨a, b⟩
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show 0 < min (1 / 2 - |p.1 - z.1|) (1 / 2 - |p.2 - z.2|) from lt_min (by linarith) (by linarith))
        rw [lt_min_iff] at hn
        exact ⟨n, by linarith [hn.1], by linarith [hn.2]⟩
      · rintro ⟨n, a, b⟩
        have : (0 : ℝ) < 1 / (n + 1) := by positivity
        exact ⟨by linarith, by linarith⟩
    have mono : Monotone fun n : ℕ => {p : ℝ × ℝ | |p.1 - z.1| < 1 / 2 - 1 / ((n : ℝ) + 1) ∧ |p.2 - z.2| < 1 / 2 - 1 / ((n : ℝ) + 1)} := by
      intro m n hmn p hp
      have hm : (m : ℝ) ≤ n := by exact_mod_cast hmn
      have : (1 : ℝ) / (n + 1) ≤ 1 / (m + 1) := one_div_le_one_div_of_le (by positivity) (by linarith)
      exact ⟨by linarith [hp.1], by linarith [hp.2]⟩
    rw [un, mono.measure_iUnion]
    refine iSup_le fun n => ?_
    -- tilt `t = min (1/64) (1/(2(n+1)))`
    obtain ⟨t, ht⟩ : ∃ t, t = min (1 / 64) (1 / (2 * ((n : ℝ) + 1))) := ⟨_, rfl⟩
    have t0 : 0 < t := by rw [ht]; exact lt_min (by norm_num) (by positivity)
    have t1 : t ≤ 1 / 64 := by rw [ht]; exact min_le_left _ _
    have t2 : 2 * t ≤ 1 / (n + 1) := by
      have : t ≤ 1 / (2 * ((n : ℝ) + 1)) := by rw [ht]; exact min_le_right _ _
      have e : 1 / (2 * ((n : ℝ) + 1)) = 1 / (n + 1) / 2 := by field_simp
      linarith
    refine le_trans (measure_mono fun p hp => ?_) (side_pos t0 t1 z)
    obtain ⟨a, b⟩ := hp
    have c1 : co t ≤ 1 := by unfold co; rw [div_le_one (by positivity)]; nlinarith
    have s1 : si t ≤ 2 * t := by unfold si; rw [div_le_iff₀ (by positivity)]; nlinarith [pow_pos t0 3]
    have cp := co_pos t0 t1
    have sp := si_pos t0 t1
    have m : ∀ {u v : ℝ}, |u| < 1 / 2 - 1 / (n + 1) → |v| < 1 / 2 - 1 / (n + 1) → |u| * co t + |v| * si t < 1 / 2 := fun {u v} hu hv => by
      have a1 : |u| * co t ≤ |u| * 1 := mul_le_mul_of_nonneg_left c1 (abs_nonneg _)
      have np : (0 : ℝ) < 1 / (n + 1) := by positivity
      have a2 : |v| * si t ≤ 1 / 2 * si t := mul_le_mul_of_nonneg_right (by linarith) sp.le
      linarith
    constructor
    · show |uc z (co t) (si t) p| < 1 / 2
      unfold uc
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_of_pos cp, abs_of_pos sp]; exact m a b
    · show |vc z (co t) (si t) p| < 1 / 2
      unfold vc
      refine (abs_add_le _ _).trans_lt ?_
      rw [abs_mul, abs_mul, abs_neg, abs_of_pos cp, abs_of_pos sp, add_comm]; exact m b a
  · exact side_pos (by positivity) (by rw [div_le_iff₀ (by positivity)]; norm_num; linarith) z

end SquareCover.Sound
