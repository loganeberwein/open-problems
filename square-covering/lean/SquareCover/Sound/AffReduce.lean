import SquareCover.Sound.AffPlane

/-! From the tables to the plane: the finite window, and the reduction of all centres and offsets to the root boxes. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- The finite window of a plane model that the tables describe. -/
def PM.win (E : PM) : GM := ⟨fun a b => E.rho (a - 7) (b - 7), fun a b => E.V (a - 7) (b - 7), fun a b => E.H (a - 7) (b - 7)⟩

theorem tsum_box {f : ℤ → ℤ → ENNReal} (h : ∀ a b, ¬ (0 ≤ a ∧ a < 40 ∧ 0 ≤ b ∧ b < 40) → f a b = 0) :
    ∑' p : ℤ × ℤ, f p.1 p.2 = ∑ a ∈ Finset.range 40, ∑ b ∈ Finset.range 40, f a b := by
  classical
  let φ : ℕ × ℕ ↪ ℤ × ℤ := ⟨fun p => ((p.1 : ℤ), (p.2 : ℤ)), fun p q e => by
    simp only [Prod.mk.injEq, Nat.cast_inj] at e; exact Prod.ext e.1 e.2⟩
  rw [tsum_eq_sum (s := (Finset.range 40 ×ˢ Finset.range 40).map φ), Finset.sum_map, Finset.sum_product]
  · rfl
  · intro p hp
    refine h _ _ fun ⟨a1, a2, a3, a4⟩ => hp ?_
    rw [Finset.mem_map]
    refine ⟨(p.1.toNat, p.2.toNat), Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega), Finset.mem_range.2 (by omega)⟩, ?_⟩
    exact Prod.ext (Int.toNat_of_nonneg a1) (Int.toNat_of_nonneg a3)

/-- A finite model as a plane model. -/
def GM.ext (M : GM) : PM :=
  let f : (ℕ → ℕ → ℕ) → ℤ → ℤ → ℕ := fun g a b => if 0 ≤ a ∧ a < 40 ∧ 0 ≤ b ∧ b < 40 then g a.toNat b.toNat else 0
  ⟨f M.rho, f M.V, f M.H⟩

theorem GM.ext_measure (M : GM) (W : ℕ) {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) : M.ext.measure W S = M.measure W S := by
  rw [PM.measure_apply _ W hS, GM.measure_apply]
  simp only [Finset.sum_add_distrib]
  have io : ∀ b : ℕ, volume.restrict (quart b) = volume.restrict (Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) := fun b => by
    unfold quart; push_cast; exact Measure.restrict_congr_set Ioo_ae_eq_Icc
  have hit : ∀ (g : ℕ → ℕ → ℕ) (a b : ℕ), a ∈ Finset.range 40 → b ∈ Finset.range 40 →
      (if (0 : ℤ) ≤ a ∧ (a : ℤ) < 40 ∧ (0 : ℤ) ≤ b ∧ (b : ℤ) < 40 then g (a : ℤ).toNat (b : ℤ).toNat else 0) = g a b := fun g a b ha hb => by
    rw [Finset.mem_range] at ha hb
    rw [ite_eq_left (by omega), Int.toNat_natCast, Int.toNat_natCast]
  refine congr_arg₂ (· + ·) (congr_arg₂ (· + ·) ?_ ?_) ?_
  · rw [tsum_box (f := fun a b => ((M.ext.rho a b : ENNReal) / W) * volume (S ∩ quart a ×ˢ quart b)) fun a b h => by
      simp only [GM.ext]; rw [ite_eq_right h]; simp]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    simp only [GM.ext]; rw [hit _ _ _ ha hb, ← Measure.restrict_apply hS]
    congr 2
    rw [cellR, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict, io, io]
  · rw [tsum_box (f := fun a b => ((M.ext.V a b : ENNReal) / W) * lv S a b) fun a b h => by
      simp only [GM.ext]; rw [ite_eq_right h]; simp]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    simp only [GM.ext]; rw [hit _ _ _ ha hb, segV, Measure.map_apply (measV _) hS, ← io, Measure.restrict_apply (measV _ hS)]
    unfold lv; push_cast; rfl
  · rw [tsum_box (f := fun a b => ((M.ext.H a b : ENNReal) / W) * lh S a b) fun a b h => by
      simp only [GM.ext]; rw [ite_eq_right h]; simp]
    refine Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun b hb => ?_
    simp only [GM.ext]; rw [hit _ _ _ ha hb, segH, Measure.map_apply (measH _) hS, ← io, Measure.restrict_apply (measH _ hS)]
    unfold lh; push_cast; rfl

/-- Points of a unit square are close to its centre. -/
theorem sq_reach {z p : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hp : p ∈ openSq 1 z c s) : (p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2 < 1 / 2 := by
  obtain ⟨a, b⟩ := hp
  rw [abs_lt] at a b
  have q : (uc z c s p) ^ 2 + (vc z c s p) ^ 2 < 1 / 2 := by nlinarith
  have : (uc z c s p) ^ 2 + (vc z c s p) ^ 2 = (c ^ 2 + s ^ 2) * ((p.1 - z.1) ^ 2 + (p.2 - z.2) ^ 2) := by unfold uc vc; ring
  rw [this, h1, one_mul] at q; exact q

theorem win_measure (E : PM) (W : ℕ) {z : ℝ × ℝ} {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hx : -(3 / 4) ≤ z.1 ∧ z.1 ≤ 23 / 4) (hy : -(3 / 4) ≤ z.2 ∧ z.2 ≤ 23 / 4) :
    E.measure W (openSq 1 z c s) = E.win.measure W (openSq 1 (z.1 + 7 / 4, z.2 + 7 / 4) c s) := by
  rw [← GM.ext_measure _ W (measurable_openSq _ _ _)]
  have inn : ∀ {a : ℤ} {x w : ℝ}, x ∈ quart a → |x - w| < 0.7072 → -(3 / 4) ≤ w ∧ w ≤ 23 / 4 → 0 ≤ a + 7 ∧ a + 7 < 40 := fun {a x w} hx hd hw => by
    obtain ⟨h1, h2⟩ := hx
    rw [abs_lt] at hd
    have a1 : (-8 : ℝ) < a := by linarith [hd.1, hw.1]
    have a2 : (a : ℝ) < 33 := by linarith [hd.2, hw.2]
    have a1 : -8 < a := by exact_mod_cast a1
    have a2 : a < 33 := by exact_mod_cast a2
    omega
  have inl : ∀ {a : ℤ} {w : ℝ}, |(a : ℝ) / 4 - w| < 0.7072 → -(3 / 4) ≤ w ∧ w ≤ 23 / 4 → 0 ≤ a + 7 ∧ a + 7 < 40 := fun {a w} hd hw => by
    rw [abs_lt] at hd
    have a1 : (-8 : ℝ) < a := by linarith [hd.1, hw.1]
    have a2 : (a : ℝ) < 33 := by linarith [hd.2, hw.2]
    have a1 : -8 < a := by exact_mod_cast a1
    have a2 : a < 33 := by exact_mod_cast a2
    omega
  have cl : ∀ {p : ℝ × ℝ}, p ∈ openSq 1 z c s → |p.1 - z.1| < 0.7072 ∧ |p.2 - z.2| < 0.7072 := fun {p} hp => by
    have := sq_reach h1 hp
    constructor <;> refine abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p.1 - z.1), sq_nonneg (p.2 - z.2)]) (by norm_num)
  have key : ∀ (f : ℤ → ℤ → ℕ) (a b : ℤ), 0 ≤ a + 7 ∧ a + 7 < 40 → 0 ≤ b + 7 ∧ b + 7 < 40 →
      f a b = if 0 ≤ a + 7 ∧ a + 7 < 40 ∧ 0 ≤ b + 7 ∧ b + 7 < 40 then f (((a + 7).toNat : ℤ) - 7) (((b + 7).toNat : ℤ) - 7) else 0 := fun f a b ha hb => by
    rw [ite_eq_left (by omega), Int.toNat_of_nonneg ha.1, Int.toNat_of_nonneg hb.1, add_sub_cancel_right, add_sub_cancel_right]
  refine mass_congr 7 7 (measurable_openSq _ _ _) (measurable_openSq _ _ _) (fun x y => ?_) (fun a b x hx' y hy' hp => ?_) (fun a b y hy' hp => ?_) fun a b x hx' hp => ?_
  · have e1 : uc (z.1 + 7 / 4, z.2 + 7 / 4) c s (x + ((7 : ℤ) : ℝ) / 4, y + ((7 : ℤ) : ℝ) / 4) = uc z c s (x, y) := by unfold uc; push_cast; ring
    have e2 : vc (z.1 + 7 / 4, z.2 + 7 / 4) c s (x + ((7 : ℤ) : ℝ) / 4, y + ((7 : ℤ) : ℝ) / 4) = vc z c s (x, y) := by unfold vc; push_cast; ring
    simp only [openSq, mem_ofPred_eq, e1, e2]
  · obtain ⟨d1, d2⟩ := cl hp
    exact key E.rho a b (inn hx' d1 hx) (inn hy' d2 hy)
  · obtain ⟨d1, d2⟩ := cl hp
    exact key E.V a b (inl d1 hx) (inn hy' d2 hy)
  · obtain ⟨d1, d2⟩ := cl hp
    exact key E.H a b (inl d2 hy) (inn hx' d1 hx)

/-- The four windows that the tables describe. -/
def PM.wins (E : PM) (r : ℕ) : GM := (PM.turn^[r] E).win

/-- **All centres in the window from the root boxes**, for one tilt. -/
theorem all_offsets (E : PM) {W lim : ℕ} {τ : ℝ} (t0 : 0 ≤ τ) (t1 : τ ≤ 442368)
    (hreg : 65536 ≤ τ → ∀ X Y : ℝ, X ∈ Icc (0 : ℝ) 2097152 → Y ∈ Icc (0 : ℝ) 2097152 → GoodW E.wins W lim X Y τ)
    (h11 : τ ≤ 65536 → ∀ u v : ℝ, u ∈ Icc (0 : ℝ) 9437184 → v ∈ Icc (0 : ℝ) 9437184 → GoodW E.wins W lim (scaled true u τ) (scaled true v τ) τ)
    (h10 : τ ≤ 65536 → ∀ u Y : ℝ, u ∈ Icc (0 : ℝ) 9437184 → Y ∈ Icc (0 : ℝ) 4194304 → Far false Y τ → GoodW E.wins W lim (scaled true u τ) Y τ)
    (h00 : τ ≤ 65536 → ∀ X Y : ℝ, X ∈ Icc (0 : ℝ) 2097152 → Y ∈ Icc (0 : ℝ) 2097152 → Far false X τ → Far false Y τ → GoodW E.wins W lim X Y τ)
    {z : ℝ × ℝ} (hx : -(3 / 4) < z.1 ∧ z.1 < 23 / 4) (hy : -(3 / 4) < z.2 ∧ z.2 < 23 / 4) :
    E.measure W (openSq 1 z (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤ ENNReal.ofReal (1 + lim / (W * 16777216)) := by
  obtain ⟨c, hc⟩ : ∃ c, c = cos (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  obtain ⟨s, hs⟩ : ∃ s, s = sin (ang (τ / 2 ^ 20)) := ⟨_, rfl⟩
  have cs1 : c ^ 2 + s ^ 2 = 1 := by rw [hc, hs]; exact cos_sq_add_sin_sq _
  have s0 : 0 ≤ s := by rw [hs, sin_tau]; positivity
  rw [← hc, ← hs]
  let P : ℝ → ℝ → Prop := fun X Y => ∀ (r : ℕ) (g h : ℤ), -3 ≤ g → g ≤ 22 → -3 ≤ h → h ≤ 22 →
    (PM.turn^[r] E).measure W (openSq 1 ((g : ℝ) / 4 + X / 2 ^ 24, (h : ℝ) / 4 + Y / 2 ^ 24) c s) ≤ ENNReal.ofReal (1 + lim / (W * 16777216))
  have ofGood : ∀ X Y, 0 ≤ X ∧ X ≤ 4194304 → 0 ≤ Y ∧ Y ≤ 4194304 → GoodW E.wins W lim X Y τ → P X Y := by
    intro X Y hX hY hh r g h g1 g2 h1 h2
    have g1' : (-3 : ℝ) ≤ g := by exact_mod_cast g1
    have g2' : (g : ℝ) ≤ 22 := by exact_mod_cast g2
    have h1' : (-3 : ℝ) ≤ h := by exact_mod_cast h1
    have h2' : (h : ℝ) ≤ 22 := by exact_mod_cast h2
    have x1 : 0 ≤ X / 2 ^ 24 := by have := hX.1; positivity
    have x2 : X / 2 ^ 24 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [hX.2]
    have y1 : 0 ≤ Y / 2 ^ 24 := by have := hY.1; positivity
    have y2 : Y / 2 ^ 24 ≤ 1 / 4 := by rw [div_le_iff₀ (by positivity)]; linarith [hY.2]
    rw [PM.turn_mod, win_measure _ W cs1 ⟨by simp only; linarith, by simp only; linarith⟩ ⟨by simp only; linarith, by simp only; linarith⟩]
    have := hh (r % 4) (Nat.mod_lt _ (by norm_num)) (g + 3).toNat (by omega) (h + 3).toNat (by omega)
    rw [← hc, ← hs] at this
    have e1 : (((g + 3).toNat : ℕ) : ℝ) = g + 3 := by
      have : (((g + 3).toNat : ℕ) : ℤ) = g + 3 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    have e2 : (((h + 3).toNat : ℕ) : ℝ) = h + 3 := by
      have : (((h + 3).toNat : ℕ) : ℤ) = h + 3 := Int.toNat_of_nonneg (by omega)
      exact_mod_cast this
    rw [e1, e2] at this
    have e3 : (g : ℝ) / 4 + X / 2 ^ 24 + 7 / 4 = (g + 3 + 4) / 4 + X / 2 ^ 24 := by ring
    have e4 : (h : ℝ) / 4 + Y / 2 ^ 24 + 7 / 4 = (h + 3 + 4) / 4 + Y / 2 ^ 24 := by ring
    simp only
    rw [e3, e4]
    convert this using 2; rfl
  have rot : ∀ X Y, P (4194304 - Y) X → P X Y := by
    intro X Y hh r g h g1 g2 h1 h2
    rw [PM.turn_sq, ← Function.iterate_succ_apply' PM.turn]
    have := hh (r + 1) (19 - h) g (by omega) (by omega) g1 g2
    have e : (5 : ℝ) - ((h : ℝ) / 4 + Y / 2 ^ 24) = ((19 - h : ℤ) : ℝ) / 4 + (4194304 - Y) / 2 ^ 24 := by push_cast; ring
    simp only
    rw [e]; exact this
  have small : ∀ X Y, 0 ≤ X → X ≤ 2097152 → 0 ≤ Y → Y ≤ 2097152 → P X Y := by
    intro X Y x0 x1 y0 y1
    rcases le_total 65536 τ with ht | ht
    · exact ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ (hreg ht X Y ⟨x0, x1⟩ ⟨y0, y1⟩)
    · have s8 : s ≤ 1 / 8 := by rw [hs, sin_tau, div_le_iff₀ (by positivity)]; nlinarith
      have near : ∀ X, 0 ≤ X → X ≤ 9437184 * s → ∃ u ∈ Icc (0 : ℝ) 9437184, scaled true u τ = X := by
        intro X x0 hX
        rcases s0.eq_or_lt with h | h
        · refine ⟨0, ⟨le_rfl, by norm_num⟩, ?_⟩
          rw [← h, mul_zero] at hX
          simp only [scaled, ite_true, zero_mul]; linarith
        · refine ⟨X / s, ⟨by positivity, by rw [div_le_iff₀ h]; exact hX⟩, ?_⟩
          simp only [scaled, ite_true, ← hs]; field_simp
      have mid : ∀ X, 9437184 * s < X → X ≤ 2097152 → Far false X τ := by
        intro X a b
        refine .inr ⟨?_, ?_⟩ <;> rw [← hs] <;> linarith
      rcases le_or_gt X (9437184 * s) with cx | cx <;> rcases le_or_gt Y (9437184 * s) with cy | cy
      · obtain ⟨u, hu, eu⟩ := near X x0 cx
        obtain ⟨v, hv, ev⟩ := near Y y0 cy
        refine ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ ?_
        rw [← eu, ← ev]; exact h11 ht u v hu hv
      · obtain ⟨u, hu, eu⟩ := near X x0 cx
        refine ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ ?_
        rw [← eu]; exact h10 ht u Y hu ⟨y0, by linarith⟩ (mid Y cy y1)
      · obtain ⟨u, hu, eu⟩ := near Y y0 cy
        refine rot _ _ (rot _ _ (rot _ _ ?_))
        rw [show (4194304 : ℝ) - (4194304 - Y) = Y by ring]
        refine ofGood Y (4194304 - X) ⟨y0, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
        rw [← eu]
        refine h10 ht u _ hu ⟨by linarith, by linarith⟩ (.inr ⟨?_, ?_⟩) <;> rw [← hs] <;> linarith
      · exact ofGood X Y ⟨x0, by linarith⟩ ⟨y0, by linarith⟩ (h00 ht X Y ⟨x0, x1⟩ ⟨y0, y1⟩ (mid X cx x1) (mid Y cy y1))
  have full : ∀ X Y, 0 ≤ X → X ≤ 4194304 → 0 ≤ Y → Y ≤ 4194304 → P X Y := by
    intro X Y x0 x1 y0 y1
    rcases le_total X 2097152 with cx | cx <;> rcases le_total Y 2097152 with cy | cy
    · exact small X Y x0 cx y0 cy
    · exact rot _ _ (small _ _ (by linarith) (by linarith) x0 cx)
    · refine rot _ _ (rot _ _ (rot _ _ ?_))
      rw [show (4194304 : ℝ) - (4194304 - Y) = Y by ring]
      exact small _ _ y0 cy (by linarith) (by linarith)
    · exact rot _ _ (rot _ _ (small _ _ (by linarith) (by linarith) (by linarith) (by linarith)))
  have f1 := Int.floor_le (4 * z.1)
  have f2 := Int.lt_floor_add_one (4 * z.1)
  have f3 := Int.floor_le (4 * z.2)
  have f4 := Int.lt_floor_add_one (4 * z.2)
  have b1 : -3 ≤ ⌊4 * z.1⌋ := Int.le_floor.2 (by push_cast; linarith [hx.1])
  have b2 : ⌊4 * z.1⌋ < 23 := Int.floor_lt.2 (by push_cast; linarith [hx.2])
  have b3 : -3 ≤ ⌊4 * z.2⌋ := Int.le_floor.2 (by push_cast; linarith [hy.1])
  have b4 : ⌊4 * z.2⌋ < 23 := Int.floor_lt.2 (by push_cast; linarith [hy.2])
  have := full ((z.1 - ⌊4 * z.1⌋ / 4) * 2 ^ 24) ((z.2 - ⌊4 * z.2⌋ / 4) * 2 ^ 24) (by nlinarith) (by nlinarith) (by nlinarith) (by nlinarith)
    0 ⌊4 * z.1⌋ ⌊4 * z.2⌋ b1 (by omega) b3 (by omega)
  rw [Function.iterate_zero, id] at this
  convert this using 3
  ext
  · simp only; field_simp; ring
  · simp only; field_simp; ring

/-- Every direction with `0 ≤ s ≤ c` is `(cos, sin)` of a tilt in the range of the checks. -/
theorem tilt_of {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (hs : 0 ≤ s) (hsc : s ≤ c) :
    ∃ τ : ℝ, 0 ≤ τ ∧ τ ≤ 442368 ∧ cos (ang (τ / 2 ^ 20)) = c ∧ sin (ang (τ / 2 ^ 20)) = s := by
  have hc : 0 < c := by nlinarith
  have eτ : 2 ^ 20 * (s / (1 + c)) / 2 ^ 20 = s / (1 + c) := by field_simp
  have e : (1 + c) ^ 2 + s ^ 2 = 2 * (1 + c) := by linear_combination h1
  refine ⟨2 ^ 20 * (s / (1 + c)), by positivity, ?_, ?_, ?_⟩
  · have : s ≤ 0.7072 := by nlinarith
    rw [mul_div_assoc', div_le_iff₀ (by positivity)]; nlinarith
  · rw [cos_ang, eτ]
    have e' : (1 + c) ^ 2 - s ^ 2 = 2 * (1 + c) * c := by linear_combination -h1
    rw [div_eq_iff (by positivity)]; field_simp; linear_combination e' - c * e
  · rw [sin_ang, eτ, div_eq_iff (by positivity)]; field_simp; linear_combination -s * e

end SquareCover.Sound
