import SquareCover.Sound.AffModels

/-! Tiny tilts on a side, part 1: the mass as a sum of rows, one or two vertical lines and areas below the density steps. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Area of a unit square below a line at height `η` above the centre. -/
noncomputable def low (c s η : ℝ) : ℝ :=
  (max 0 (η + (c + s) / 2) ^ 2 - max 0 (η + (c - s) / 2) ^ 2 - max 0 (η - (c - s) / 2) ^ 2 + max 0 (η - (c + s) / 2) ^ 2) / (2 * s * c)

theorem cone_low {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (v : ℝ × ℝ) {X Y : ℝ} (hX : v.1 ≤ X) (hXY : (Y - v.2) * c ≤ (X - v.1) * s) :
    G (coneAt c s v) X Y = max 0 (Y - v.2) ^ 2 / (2 * s * c) := by
  unfold G; rw [cone_shift]
  rcases le_or_gt (Y - v.2) 0 with h | h
  · rw [tip_zero hc hs h, max_eq_left h]; simp
  · rw [lemmaH5 hc hs h1 h, ite_eq_left (sub_nonneg.2 hX), max_eq_left (sub_nonpos.2 hXY), max_eq_right h.le]; ring

theorem G_low {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) {X Y : ℝ} (hX : z.1 + 1 ≤ X) (hXY : (Y - z.2 + 1) * c ≤ (X - z.1 - 1) * s) :
    G (rectC c s z (1 / 2) (1 / 2)) X Y = low c s (Y - z.2) := by
  have c1 : c ≤ 1 := by nlinarith
  have s1 : s ≤ 1 := by nlinarith
  rw [rectC_eq h1]
  have g := G_rect hc hs h1 (z.1 + 1 / 2 * s - 1 / 2 * c, z.2 - (1 / 2 * s + 1 / 2 * c)) (a := 2 * (1 / 2)) (b := 2 * (1 / 2)) (by norm_num) (by norm_num) X Y
  rw [cone_low hc hs h1 _ (by simp only; linarith) (by simp only; nlinarith), cone_low hc hs h1 _ (by simp only; linarith) (by simp only; nlinarith),
    cone_low hc hs h1 _ (by simp only; linarith) (by simp only; nlinarith), cone_low hc hs h1 _ (by simp only; linarith) (by simp only; nlinarith)] at g
  have e1 : Y - (z.2 - (1 / 2 * s + 1 / 2 * c)) = Y - z.2 + (c + s) / 2 := by ring
  have e2 : Y - (z.2 - (1 / 2 * s + 1 / 2 * c) + 2 * (1 / 2) * s) = Y - z.2 + (c - s) / 2 := by ring
  have e3 : Y - (z.2 - (1 / 2 * s + 1 / 2 * c) + 2 * (1 / 2) * c) = Y - z.2 - (c - s) / 2 := by ring
  have e4 : Y - (z.2 - (1 / 2 * s + 1 / 2 * c) + 2 * (1 / 2) * s + 2 * (1 / 2) * c) = Y - z.2 - (c + s) / 2 := by ring
  simp only at g
  rw [e1, e2, e3, e4] at g
  unfold low; rw [add_div, sub_div, sub_div]; linarith

section
variable {c s η : ℝ} (hc : 0 < c) (hs : 0 < s) (hsc : s ≤ c)
include hc hs hsc

theorem low_one (h : (c + s) / 2 ≤ η) : low c s η = 1 := by
  unfold low
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), div_eq_one_iff_eq (by positivity)]; ring
theorem low_top (h1 : (c - s) / 2 ≤ η) (h2 : η ≤ (c + s) / 2) : low c s η = 1 - ((c + s) / 2 - η) ^ 2 / (2 * s * c) := by
  unfold low
  rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; field_simp; ring
theorem low_bot (h1 : -((c + s) / 2) ≤ η) (h2 : η ≤ -((c - s) / 2)) : low c s η = (η + (c + s) / 2) ^ 2 / (2 * s * c) := by
  unfold low
  rw [max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; ring
theorem low_nn : 0 ≤ low c s η := by
  have k : 0 < 2 * s * c := by positivity
  rcases le_total η (-((c + s) / 2)) with a | a
  · unfold low; rw [max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; simp
  rcases le_total η (-((c - s) / 2)) with b | b
  · rw [low_bot hc hs hsc a b]; positivity
  unfold low
  refine div_nonneg ?_ k.le
  rcases le_total η ((c - s) / 2) with d | d
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; nlinarith
  rcases le_total η ((c + s) / 2) with e | e
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; nlinarith [mul_pos hs hc]
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]; nlinarith [mul_pos hs hc]
theorem low_mid (h : η ≤ (c - s) / 2) : 1 / 2 + η / c ≤ low c s η := by
  have k : 0 < 2 * s * c := by positivity
  have e : 1 / 2 + η / c = s * (2 * η + c) / (2 * s * c) := by field_simp; ring
  rcases le_total η (-((c + s) / 2)) with a | a
  · refine le_trans ?_ (low_nn hc hs hsc)
    rw [e]; exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) k.le
  rw [e]
  rcases le_total η (-((c - s) / 2)) with b | b
  · rw [low_bot hc hs hsc a b]; gcongr; nlinarith [sq_nonneg (η + (c - s) / 2)]
  · unfold low; rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_left (by linarith), max_eq_left (by linarith)]; gcongr; nlinarith
theorem low_mid' (h1 : (c - s) / 2 ≤ η) (h2 : η ≤ (c + s) / 2) : 1 / 2 + η / c - (η - (c - s) / 2) ^ 2 / (2 * s * c) ≤ low c s η := by
  rw [low_top hc hs hsc h1 h2]; refine le_of_eq ?_; field_simp; ring
end

/-! ### The sum -/

/-- Mass below `r` of a line with densities `v b` on the pieces `[b/4, (b+1)/4]`. -/
noncomputable def cu (v : ℕ → ℕ) (r : ℝ) : ℝ := cumR v 40 (r * 16777216) / 16777216

theorem cu_mono (v : ℕ → ℕ) : Monotone (cu v) := fun _ _ h => div_le_div_of_nonneg_right (cumR_mono v 40 (by linarith)) (by norm_num)

/-- Row at height `j/4` above the side, in the window (`x = 7/4` is an integer line). -/
def rowv (j b : ℕ) : ℕ := sh j ((b + 1) % 4)
/-- Integer lines in the window. -/
def linv (b : ℕ) : ℕ := if 7 ≤ b then sv (b - 7) else 0

theorem win_V (a b : ℕ) : (sideM.win).V a b = if a % 4 = 3 then linv b else 0 := by
  show (if ((a : ℤ) - 7) % 4 = 0 ∧ 0 ≤ (b : ℤ) - 7 then sv ((b : ℤ) - 7).toNat else 0) = _
  unfold linv
  rw [show ((b : ℤ) - 7).toNat = b - 7 by omega]
  split_ifs <;> first | rfl | omega
theorem win_H (a b : ℕ) : (sideM.win).H a b = if 7 ≤ a then rowv (a - 7) b else 0 := by
  show (if 0 ≤ (a : ℤ) - 7 then sh ((a : ℤ) - 7).toNat (((b : ℤ) - 7) % 4).toNat else 0) = _
  unfold rowv
  rw [show ((a : ℤ) - 7).toNat = a - 7 by omega, show (((b : ℤ) - 7) % 4).toNat = (b + 1) % 4 by omega]
  split_ifs <;> first | rfl | omega
theorem win_rho (a b : ℕ) : (sideM.win).rho a b = if 7 ≤ b then sr (b - 7) else 0 := by
  show (if 0 ≤ (b : ℤ) - 7 then sr ((b : ℤ) - 7).toNat else 0) = _
  rw [show ((b : ℤ) - 7).toNat = b - 7 by omega]
  split_ifs <;> first | rfl | omega

theorem cu_zero (r : ℝ) : cumR (fun _ => 0) 40 r = 0 := by simp [cumR]

/-- **The mass of a square in the window.** `lo a, hi a` contain the chord on row `a`, `lo' a, hi' a` the chord on the line `x = a/4`. -/
theorem side_sum {z : ℝ × ℝ} {c s : ℝ} (hc : 0 < c) (hs : 0 < s) (h1 : c ^ 2 + s ^ 2 = 1) (hx : 1 ≤ z.1 ∧ z.1 ≤ 9)
    (lo hi lo' hi' : ℕ → ℝ) (hr : ∀ a, lo a ≤ hi a ∧ ∀ x, (x, (a : ℝ) / 4) ∈ openSq 1 z c s → lo a ≤ x ∧ x ≤ hi a)
    (hv : ∀ a, lo' a ≤ hi' a ∧ ∀ y, ((a : ℝ) / 4, y) ∈ openSq 1 z c s → lo' a ≤ y ∧ y ≤ hi' a) :
    sideM.win.measure 10000 (openSq 1 z c s) ≤ ENNReal.ofReal ((∑ j ∈ Finset.range 12, (cu (rowv j) (hi (j + 7)) - cu (rowv j) (lo (j + 7))) +
      ∑ m ∈ Finset.range 10, (cu linv (hi' (4 * m + 3)) - cu linv (lo' (4 * m + 3))) +
      (10000 - (528 * low c s (7 / 4 - z.2) + 3594 * low c s (13 / 4 - z.2) + 199 * low c s (17 / 4 - z.2) + 4165 * low c s (18 / 4 - z.2) + 1514 * low c s (19 / 4 - z.2)))) / 10000) := by
  set S := openSq 1 z c s with hS
  have mS : MeasurableSet S := measurable_openSq _ _ _
  have vS : volume S = 1 := Layer.volume_openSq z h1
  have fS : volume S ≠ ⊤ := by rw [vS]; exact ENNReal.one_ne_top
  have near : ∀ p ∈ S, z.1 - 3 / 4 < p.1 ∧ p.1 < z.1 + 3 / 4 := fun p hp => by
    have := sq_reach h1 hp
    constructor <;> by_contra g <;> push Not at g <;> nlinarith [sq_nonneg (p.2 - z.2)]
  -- area below a height
  have GS : ∀ Y, (Y - z.2 + 1) * c ≤ (10 - z.1 - 1) * s → True := fun _ _ => trivial
  have key : ∀ Y : ℝ, G S 10 Y = low c s (Y - z.2) := by
    intro Y
    obtain ⟨X, hX1, hX2⟩ : ∃ X, z.1 + 1 ≤ X ∧ (Y - z.2 + 1) * c ≤ (X - z.1 - 1) * s := by
      refine ⟨z.1 + 1 + |(Y - z.2 + 1) * c| / s, by have : 0 ≤ |(Y - z.2 + 1) * c| / s := by positivity
                                                    linarith, ?_⟩
      have : (z.1 + 1 + |(Y - z.2 + 1) * c| / s - z.1 - 1) * s = |(Y - z.2 + 1) * c| := by field_simp; ring
      rw [this]; exact le_abs_self _
    rw [← G_low hc hs h1 z hX1 hX2]
    unfold G; congr 1
    refine le_antisymm (measure_mono fun p ⟨hp, a, b⟩ => ⟨⟨(le_of_lt hp.1).trans (by norm_num), (le_of_lt hp.2).trans (by norm_num)⟩, ?_, b⟩) ?_
    · have := (near p hp).2; linarith
    · -- the boundary has measure zero
      have sub : rectC c s z (1 / 2) (1 / 2) ⊆ S ∪ ({p | uc z c s p = 1 / 2} ∪ {p | uc z c s p = -(1 / 2)} ∪ ({p | vc z c s p = 1 / 2} ∪ {p | vc z c s p = -(1 / 2)})) := by
        rintro p ⟨a, b⟩
        by_cases a' : |uc z c s p| < 1 / 2
        · by_cases b' : |vc z c s p| < 1 / 2
          · exact .inl ⟨a', b'⟩
          · refine .inr (.inr ?_)
            exact (abs_eq (by norm_num)).1 (le_antisymm b (not_lt.1 b'))
        · refine .inr (.inl ?_)
          exact (abs_eq (by norm_num)).1 (le_antisymm a (not_lt.1 a'))
      have nz : ∀ r : ℝ, volume {p : ℝ × ℝ | uc z c s p = r} = 0 ∧ volume {p : ℝ × ℝ | vc z c s p = r} = 0 := fun r => by
        constructor
        · have := vol_line c s (r + z.1 * c + z.2 * s) (.inl hc.ne')
          refine measure_mono_null (fun p hp => ?_) this
          have hp : uc z c s p = r := hp
          unfold uc at hp
          first | (show p.1 * c + p.2 * s = _; linarith) | (show c * p.1 + s * p.2 = _; linarith)
        · have := vol_line (-s) c (r - z.1 * s + z.2 * c) (.inr hc.ne')
          refine measure_mono_null (fun p hp => ?_) this
          have hp : vc z c s p = r := hp
          unfold vc at hp
          first | (show p.1 * (-s) + p.2 * c = _; linarith) | (show (-s) * p.1 + c * p.2 = _; linarith)
      refine (measure_mono (inter_subset_inter_left _ sub)).trans ?_
      rw [union_inter_distrib_right]
      refine (measure_union_le _ _).trans ?_
      rw [measure_mono_null inter_subset_left (measure_union_null (measure_union_null (nz _).1 (nz _).1) (measure_union_null (nz _).2 (nz _).2)), add_zero]
      exact measure_mono fun p ⟨hp, _, b⟩ => ⟨hp, by have := (near p hp).2; linarith [hx.2], b⟩
  have G0 : ∀ Y, G S 0 Y = 0 := fun Y => by
    unfold G
    rw [show S ∩ {p : ℝ × ℝ | p.1 ≤ 0 ∧ p.2 ≤ Y} = ∅ from eq_empty_iff_forall_notMem.2 fun p ⟨hp, a, _⟩ => by have := (near p hp).1; linarith [hx.1]]
    simp
  have Gle : G S 10 10 ≤ 1 := by
    unfold G
    refine (ENNReal.toReal_mono fS (measure_mono inter_subset_left)).trans ?_
    rw [vS]; simp
  have strip : ∀ b : ℕ, ∑ a ∈ Finset.range 40, (volume (S ∩ cellR a b)).toReal = G S 10 ((b + 1 : ℝ) / 4) - G S 10 ((b : ℝ) / 4) := by
    intro b
    have t : ∀ a : ℕ, (volume (S ∩ cellR a b)).toReal = (G S (((a + 1 : ℕ) : ℝ) / 4) ((b + 1 : ℝ) / 4) - G S (((a + 1 : ℕ) : ℝ) / 4) ((b : ℝ) / 4)) -
        (G S ((a : ℝ) / 4) ((b + 1 : ℝ) / 4) - G S ((a : ℝ) / 4) ((b : ℝ) / 4)) := fun a => by
      have := G_cell mS fS (X0 := (a : ℝ) / 4) (X1 := (a + 1 : ℝ) / 4) (Y0 := (b : ℝ) / 4) (Y1 := (b + 1 : ℝ) / 4) (by linarith) (by linarith)
      unfold cellR; push_cast; linarith
    rw [Finset.sum_congr rfl fun a _ => t a, Finset.sum_range_sub (fun a : ℕ => G S ((a : ℝ) / 4) ((b + 1 : ℝ) / 4) - G S ((a : ℝ) / 4) ((b : ℝ) / 4))]
    norm_num [G0]
  have area : ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, (sideM.win.rho a b : ℝ) * (volume (S ∩ cellR a b)).toReal ≤
      10000 - (528 * low c s (7 / 4 - z.2) + 3594 * low c s (13 / 4 - z.2) + 199 * low c s (17 / 4 - z.2) + 4165 * low c s (18 / 4 - z.2) + 1514 * low c s (19 / 4 - z.2)) := by
    rw [Finset.sum_comm]
    have e : ∀ b ∈ Finset.range 40, ∑ a ∈ Finset.range 40, (sideM.win.rho a b : ℝ) * (volume (S ∩ cellR a b)).toReal =
        ((if 7 ≤ b then sr (b - 7) else 0 : ℕ) : ℝ) * (G S 10 (((b + 1 : ℕ) : ℝ) / 4) - G S 10 ((b : ℝ) / 4)) := fun b _ => by
      rw [Finset.sum_congr rfl fun a _ => by rw [win_rho], ← Finset.mul_sum, strip]; push_cast; rfl
    rw [Finset.sum_congr rfl e, ← key, ← key, ← key, ← key, ← key]
    have v : ∀ b < 40, (if 7 ≤ b then sr (b - 7) else 0) = if b < 7 then 0 else if b < 13 then 528 else if b < 17 then 4122 else if b < 18 then 4321 else if b < 19 then 8486 else 10000 := by decide +kernel
    rw [Finset.sum_congr rfl fun b hb => by rw [v b (Finset.mem_range.1 hb)]]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero]
    norm_num
    linarith
  have scale : ∀ {v : ℕ → ℕ} {l h : ℝ}, cumR v 40 (h * 16777216) - cumR v 40 (l * 16777216) ≤ 16777216 * (cu v h - cu v l) := fun {v l h} => by
    unfold cu; linarith
  refine (gm_le (M := sideM.win) (by norm_num) mS fS (fun a => if a % 4 = 3 then 16777216 * (cu linv (hi' a) - cu linv (lo' a)) else 0)
    (fun a => if 7 ≤ a then 16777216 * (cu (rowv (a - 7)) (hi a) - cu (rowv (a - 7)) (lo a)) else 0) _ (fun a _ => ?_) (fun a _ => ?_) area).trans (ENNReal.ofReal_le_ofReal ?_)
  · refine ⟨lo' a * 16777216, hi' a * 16777216, by linarith [(hv a).1], fun y hy => ?_, ?_⟩
    · have := (hv a).2 y hy; constructor <;> linarith [this.1, this.2]
    · split_ifs with g
      · rw [show sideM.win.V a = linv from funext fun b => by rw [win_V, ite_eq_left g]]; exact scale
      · rw [show sideM.win.V a = fun _ => 0 from funext fun b => by rw [win_V, ite_eq_right g], cu_zero, cu_zero]; simp
  · refine ⟨lo a * 16777216, hi a * 16777216, by linarith [(hr a).1], fun y hy => ?_, ?_⟩
    · have := (hr a).2 y hy; constructor <;> linarith [this.1, this.2]
    · split_ifs with g
      · rw [show sideM.win.H a = rowv (a - 7) from funext fun b => by rw [win_H, ite_eq_left g]]; exact scale
      · rw [show sideM.win.H a = fun _ => 0 from funext fun b => by rw [win_H, ite_eq_right g], cu_zero, cu_zero]; simp
  · have r12 : ∀ j, 12 ≤ j → ∀ l h, cu (rowv j) h - cu (rowv j) l = 0 := fun j hj l h => by
      have : rowv j = fun _ => 0 := funext fun b => by unfold rowv sh; rw [cond_ble_pos hj]
      rw [this]; unfold cu; rw [cu_zero, cu_zero]; simp
    have s1 : ∑ a ∈ Finset.range 40, (if a % 4 = 3 then 16777216 * (cu linv (hi' a) - cu linv (lo' a)) else 0) =
        16777216 * ∑ m ∈ Finset.range 10, (cu linv (hi' (4 * m + 3)) - cu linv (lo' (4 * m + 3))) := by
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
    have s2 : ∑ a ∈ Finset.range 40, (if 7 ≤ a then 16777216 * (cu (rowv (a - 7)) (hi a) - cu (rowv (a - 7)) (lo a)) else 0) =
        16777216 * ∑ j ∈ Finset.range 12, (cu (rowv j) (hi (j + 7)) - cu (rowv j) (lo (j + 7))) := by
      rw [show (40 : ℕ) = 19 + 21 from rfl, Finset.sum_range_add, Finset.sum_eq_zero (s := Finset.range 21) fun a _ => ?_]
      · simp only [Finset.sum_range_succ, Finset.sum_range_zero]; norm_num; ring
      · rw [ite_eq_left (by omega), r12 (19 + a - 7) (by omega)]; simp
    rw [s1, s2]
    refine le_of_eq ?_
    push_cast
    rw [div_eq_div_iff (by norm_num) (by norm_num)]; ring

end SquareCover.Sound
