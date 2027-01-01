import SquareCover.Sound.AffLeaf

/-! Soundness of `boxR` (tilts `≥ 1/16`). -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

/-! ### Convexity -/

theorem conv_lin (a b x y : ℝ) : ConvexOn ℝ (Icc x y) fun t => a * t + b := by
  refine ⟨convex_Icc x y, fun u _ v _ p q _ _ h => ?_⟩
  simp only [smul_eq_mul]
  have e : q = 1 - p := by linarith
  subst e; exact le_of_eq (by ring)

theorem sq_conv {p q x y : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) : (p * x + q * y) ^ 2 ≤ p * x ^ 2 + q * y ^ 2 := by
  have e : q = 1 - p := by linarith
  subst e; nlinarith [mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x - y))]

theorem inv_conv {p q u v : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : p + q = 1) (hu : 0 < u) (hv : 0 < v) : 1 / (p * u + q * v) ≤ p * (1 / u) + q * (1 / v) := by
  have := (conv_inv (a := min u v) (b := max u v) (lt_min hu hv)).2 ⟨min_le_left _ _, le_max_left _ _⟩ ⟨min_le_right _ _, le_max_right _ _⟩ hp hq h
  simpa only [smul_eq_mul] using this

/-- `1/(N - g(t))` is convex when `g` is convex and stays below `N`. -/
theorem conv_inv_sub {g : ℝ → ℝ} {N a b : ℝ} (hg : ConvexOn ℝ (Icc a b) g) (hN : ∀ t ∈ Icc a b, g t < N) :
    ConvexOn ℝ (Icc a b) fun t => 1 / (N - g t) := by
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq h => ?_⟩
  have m := (convex_Icc a b) hx hy hp hq h
  have k := hg.2 hx hy hp hq h
  simp only [smul_eq_mul] at k m ⊢
  have u := sub_pos.2 (hN x hx)
  have v := sub_pos.2 (hN y hy)
  have w := sub_pos.2 (hN _ m)
  refine le_trans ?_ (inv_conv hp hq h u v)
  have e : p * (N - g x) + q * (N - g y) = N - (p * g x + q * g y) := by linear_combination N * h
  have pos : 0 < p * (N - g x) + q * (N - g y) := by
    rcases hp.eq_or_lt with h0 | h0
    · rw [← h0, zero_add] at h; rw [← h0, h]; linarith
    · have := mul_pos h0 u; have := mul_nonneg hq v.le; linarith
  exact one_div_le_one_div_of_le pos (by rw [e]; linarith)

/-- `t g(t)` is convex on `t ≥ 0` when `g` is convex, and increasing on the ends. -/
theorem conv_mul_id {g : ℝ → ℝ} {a b : ℝ} (ha : 0 ≤ a) (hg : ConvexOn ℝ (Icc a b) g) (hm : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x ≤ y → g x ≤ g y) :
    ConvexOn ℝ (Icc a b) fun t => t * g t := by
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq h => ?_⟩
  have m := (convex_Icc a b) hx hy hp hq h
  have k := hg.2 hx hy hp hq h
  simp only [smul_eq_mul] at k m ⊢
  have k' := mul_le_mul_of_nonneg_left k (ha.trans m.1)
  have pr : 0 ≤ (y - x) * (g y - g x) := by
    rcases le_total x y with c | c
    · exact mul_nonneg (sub_nonneg.2 c) (sub_nonneg.2 (hm x hx y hy c))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.2 c) (sub_nonpos.2 (hm y hy x hx c))
  have e : p * (x * g x) + q * (y * g y) - (p * x + q * y) * (p * g x + q * g y) = p * q * ((y - x) * (g y - g x)) := by
    have e : q = 1 - p := by linarith
    subst e; ring
  have := mul_nonneg (mul_nonneg hp hq) pr
  linarith

theorem conv_sq (a b : ℝ) : ConvexOn ℝ (Icc a b) fun t : ℝ => t ^ 2 :=
  ⟨convex_Icc a b, fun x _ y _ p q hp hq h => by simp only [smul_eq_mul]; exact sq_conv hp hq h⟩

theorem conv_scale {f : ℝ → ℝ} {a b : ℝ} (hf : ConvexOn ℝ (Icc a b) f) {c : ℝ} (hc : 0 ≤ c) (u v : ℝ) : ConvexOn ℝ (Icc a b) fun t => c * f t + (u * t + v) :=
  (hf.smul hc).add (conv_lin u v a b)

/-! ### Enclosures of the trigonometric functions -/

theorem enc_fun {ta tb na da nb db nm dm : ℕ} {K : En → Bool} (h : Aff.enc (na / da) (nb / db) (nm / dm) (fun m h d => K ⟨m, h, d⟩) = true)
    (hab : ta ≤ tb) {f : ℝ → ℝ} (hf : Bent f ta tb) (ha : 0 < da) (hb : 0 < db) (hm : 0 < dm)
    (fa : f ta = (na : ℝ) / da) (fb : f tb = (nb : ℝ) / db) (fm : f (((ta : ℝ) + tb) / 2) = (nm : ℝ) / dm) :
    ∃ E, K E = true ∧ ∀ t : ℝ, |t| ≤ 1 → IsEnc E (f (((ta : ℝ) + tb) / 2 + ((tb : ℝ) - ta) / 2 * t)) t := by
  have fl : ∀ n d : ℕ, 0 < d → ((n / d : ℕ) : ℝ) ≤ (n : ℝ) / d ∧ (n : ℝ) / d < ((n / d : ℕ) : ℝ) + 1 := fun n d hd =>
    ⟨Nat.cast_div_le, by
      rw [div_lt_iff₀ (by exact_mod_cast hd)]
      have a1 := Nat.div_add_mod n d
      have a2 := Nat.mod_lt n hd
      have : n < (n / d + 1) * d := by rw [add_mul, one_mul, mul_comm]; omega
      exact_mod_cast this⟩
  obtain ⟨H, d, h, e⟩ := enc_sound h (fl na da ha) (fl nb db hb) (fl nm dm hm)
  refine ⟨_, h, fun t ht => e _ t ht ?_⟩
  have := hf.enc (Nat.cast_le.2 hab) ht
  rwa [fa, fb, fm] at this

/-- Chord conditions from the frame. -/
theorem condR_of {vert : Bool} {c s Y E y : ℝ} (hc : 0 < c) (hs : 0 < s)
    (k1 : |(y - Y) * c - cond vert (-1) 1 * E * s| < 8388608) (k2 : |(y - Y) * s + cond vert (-1) 1 * E * c| < 8388608) :
    CondR vert (8388608 / s) (8388608 / c) (c / s * 16777216) (s / c * 16777216) Y E y := by
  rw [abs_lt] at k1 k2
  have e1 : ∀ σ : ℝ, σ * (s / c * 16777216 * E / 16777216) = σ * E * s / c := fun σ => by field_simp
  have e2 : ∀ σ : ℝ, σ * (c / s * 16777216 * E / 16777216) = σ * E * c / s := fun σ => by field_simp
  unfold CondR
  rw [e1, e2]
  have a1 : y - Y < (8388608 + cond vert (-1) 1 * E * s) / c := by rw [lt_div_iff₀ hc]; linarith
  have a2 : (-8388608 + cond vert (-1) 1 * E * s) / c < y - Y := by rw [div_lt_iff₀ hc]; linarith
  have a3 : y - Y < (8388608 - cond vert (-1) 1 * E * c) / s := by rw [lt_div_iff₀ hs]; linarith
  have a4 : (-8388608 - cond vert (-1) 1 * E * c) / s < y - Y := by rw [div_lt_iff₀ hs]; linarith
  rw [add_div] at a1 a2
  rw [sub_div] at a3 a4
  rw [neg_div] at a2 a4
  exact ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Outer and inner rectangle -/

theorem rectC_fin {c s : ℝ} (h1 : c ^ 2 + s ^ 2 = 1) (z : ℝ × ℝ) (a b : ℝ) : volume (rectC c s z a b) ≠ ⊤ := by
  have hsub : rectC c s z a b ⊆ Icc (z.1 - (a + b)) (z.1 + (a + b)) ×ˢ Icc (z.2 - (a + b)) (z.2 + (a + b)) := by
    rintro p ⟨u, v⟩
    have hc1 : |c| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
    have hs1 : |s| ≤ 1 := by rw [abs_le]; constructor <;> nlinarith [sq_nonneg c]
    have e1 : p.1 - z.1 = uc z c s p * c - vc z c s p * s := by unfold uc vc; linear_combination -(p.1 - z.1) * h1
    have e2 : p.2 - z.2 = uc z c s p * s + vc z c s p * c := by unfold uc vc; linear_combination -(p.2 - z.2) * h1
    have m : ∀ {t w B : ℝ}, |t| ≤ B → |w| ≤ 1 → |t * w| ≤ B := fun {t w B} h0 h2 => by
      rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) h2).trans h0
    have a1 := abs_le.1 (m u hc1)
    have a2 := abs_le.1 (m v hs1)
    have a3 := abs_le.1 (m u hs1)
    have a4 := abs_le.1 (m v hc1)
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2]
  refine ne_top_of_le_ne_top ?_ (measure_mono hsub)
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top

theorem outer_sub {z z₀ : ℝ × ℝ} {θ θ₀ h dx dy a b : ℝ} (hθ : |θ - θ₀| ≤ 2 * h) (hx : |z.1 - z₀.1| ≤ dx) (hy : |z.2 - z₀.2| ≤ dy)
    (c0 : 0 ≤ cos θ₀) (s0 : 0 ≤ sin θ₀) (ha : h + cos θ₀ * dx + sin θ₀ * dy ≤ a) (hb : h + sin θ₀ * dx + cos θ₀ * dy ≤ b) :
    openSq 1 z (cos θ) (sin θ) ⊆ rectC (cos θ₀) (sin θ₀) z₀ (1 / 2 + a) (1 / 2 + b) := by
  intro p hp
  obtain ⟨u, v⟩ := lemma1 hθ hx hy hp
  rw [abs_of_nonneg c0, abs_of_nonneg s0] at u v
  exact ⟨by linarith, by linarith⟩

theorem inner_sub {z z₀ : ℝ × ℝ} {θ θ₀ h dx dy a b : ℝ} (hθ : |θ - θ₀| ≤ 2 * h) (h0 : 0 < h) (hx : |z.1 - z₀.1| ≤ dx) (hy : |z.2 - z₀.2| ≤ dy)
    (c0 : 0 ≤ cos θ₀) (s0 : 0 ≤ sin θ₀) (ha : h + cos θ₀ * dx + sin θ₀ * dy ≤ a) (hb : h + sin θ₀ * dx + cos θ₀ * dy ≤ b) :
    rectC (cos θ₀) (sin θ₀) z₀ (1 / 2 - a) (1 / 2 - b) ⊆ openSq 1 z (cos θ) (sin θ) := by
  rintro p ⟨u, v⟩
  have m : ∀ {t w B : ℝ}, |t| ≤ B → 0 ≤ w → |t * w| ≤ w * B := fun {t w B} g1 g2 => by
    rw [abs_mul, abs_of_nonneg g2, mul_comm]; exact mul_le_mul_of_nonneg_left g1 g2
  have b1 := abs_le.1 (m hx c0)
  have b2 := abs_le.1 (m hy s0)
  have b3 := abs_le.1 (m hx s0)
  have b4 := abs_le.1 (m hy c0)
  rw [abs_le] at u v
  -- coordinates of `p - z` in the frame `θ₀`
  have e1 : uc z (cos θ₀) (sin θ₀) p = uc z₀ (cos θ₀) (sin θ₀) p - ((z.1 - z₀.1) * cos θ₀ + (z.2 - z₀.2) * sin θ₀) := by unfold uc; ring
  have e2 : vc z (cos θ₀) (sin θ₀) p = vc z₀ (cos θ₀) (sin θ₀) p - (-((z.1 - z₀.1) * sin θ₀) + (z.2 - z₀.2) * cos θ₀) := by unfold vc; ring
  have U : |uc z (cos θ₀) (sin θ₀) p| ≤ 1 / 2 - h := by rw [e1, abs_le]; constructor <;> linarith [u.1, u.2, b1.1, b1.2, b2.1, b2.2]
  have V : |vc z (cos θ₀) (sin θ₀) p| ≤ 1 / 2 - h := by rw [e2, abs_le]; constructor <;> linarith [v.1, v.2, b3.1, b3.2, b4.1, b4.2]
  have hh : 0 ≤ 1 / 2 - h := (abs_nonneg _).trans U
  have f1 := frame_u z z p θ₀ θ
  have f2 := frame_v z z p θ₀ θ
  simp only [sub_self, zero_mul, neg_zero, add_zero] at f1 f2
  have hs : |sin (θ₀ - θ)| ≤ 2 * h := by
    refine (abs_sin_le_abs).trans ?_
    rw [abs_sub_comm]; exact hθ
  have hc : |cos (θ₀ - θ)| ≤ 1 := abs_cos_le_one _
  have q : (1 / 2 - h) * 1 + (1 / 2 - h) * (2 * h) < 1 / 2 := by nlinarith
  have w1 := mul_le_mul U hc (abs_nonneg _) hh
  have w2 := mul_le_mul V hs (abs_nonneg _) hh
  have w3 := mul_le_mul U hs (abs_nonneg _) hh
  have w4 := mul_le_mul V hc (abs_nonneg _) hh
  rw [← abs_mul] at w1 w2 w3 w4
  constructor
  · show |uc z (cos θ) (sin θ) p| < 1 / 2
    rw [f1]; exact (abs_sub _ _).trans_lt (by linarith)
  · show |vc z (cos θ) (sin θ) p| < 1 / 2
    rw [f2]; exact (abs_add_le _ _).trans_lt (by linarith)

/-- The bound for all translates in the window. -/
def GoodW (M : ℕ → GM) (W lim : ℕ) (X Y τ : ℝ) : Prop := ∀ r : ℕ, r < 4 → ∀ gx : ℕ, gx < 26 → ∀ gy : ℕ, gy < 26 →
  (M r).measure W (openSq 1 (((gx : ℝ) + 4) / 4 + X / 2 ^ 24, ((gy : ℝ) + 4) / 4 + Y / 2 ^ 24) (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤
    ENNReal.ofReal (1 + lim / (W * 16777216))

/-- The four functions for tilts `≥ 1/16` and their enclosures. -/
theorem bent4 {ta tb : ℕ} (h0 : 0 < ta) (h1 : tb < 1048576) :
    Bent (fun t => 4 * (1099511627776 + t * t) / t) ta tb ∧ Bent (fun t => 8 * (1099511627776 - t * t) / t) ta tb ∧
    Bent (fun t => 8388608 * (1099511627776 + t * t) / (1099511627776 - t * t)) ta tb ∧
    Bent (fun t => 35184372088832 * t / (1099511627776 - t * t)) ta tb := by
  have a0 : (0 : ℝ) < ta := by exact_mod_cast h0
  have b1 : (tb : ℝ) < 1048576 := by exact_mod_cast h1
  have pos : ∀ t ∈ Icc (ta : ℝ) tb, 0 < t ∧ t ^ 2 < 1099511627776 := fun t ht => by
    have t0 := a0.trans_le ht.1
    have := ht.2.trans_lt b1
    exact ⟨t0, by nlinarith⟩
  have ci := conv_inv (a := (ta : ℝ)) (b := tb) a0
  have cg := conv_inv_sub (N := 1099511627776) (conv_sq (ta : ℝ) tb) fun t ht => (pos t ht).2
  have cm := conv_mul_id a0.le cg fun x hx y hy hxy => by
    have := (pos x hx).1
    exact one_div_le_one_div_of_le (sub_pos.2 (pos y hy).2) (by nlinarith)
  refine ⟨.inl ?_, .inl ?_, .inl ?_, .inl ?_⟩
  · refine (conv_scale ci (c := 4398046511104) (by norm_num) 4 0).congr fun t ht => ?_
    have := (pos t ht).1; simp only; field_simp; ring
  · refine (conv_scale ci (c := 8796093022208) (by norm_num) (-8) 0).congr fun t ht => ?_
    have := (pos t ht).1; simp only; field_simp; ring
  · refine (conv_scale cg (c := 18446744073709551616) (by norm_num) 0 (-8388608)).congr fun t ht => ?_
    have := sub_pos.2 (pos t ht).2
    have e : (1099511627776 : ℝ) - t * t = 1099511627776 - t ^ 2 := by ring
    simp only; rw [e]; field_simp; ring
  · refine (conv_scale cm (c := 35184372088832) (by norm_num) 0 0).congr fun t ht => ?_
    have := sub_pos.2 (pos t ht).2
    have e : (1099511627776 : ℝ) - t * t = 1099511627776 - t ^ 2 := by ring
    simp only; rw [e]; field_simp; ring

theorem in_unit {c w : ℕ} {X : ℝ} (h : In c w X) : ∃ ξ : ℝ, |ξ| ≤ 1 ∧ X = c + w * ξ := by
  have a := abs_in h
  rcases Nat.eq_zero_or_pos w with h0 | h0
  · refine ⟨0, by norm_num, ?_⟩
    subst h0
    rw [Nat.cast_zero, abs_le] at a
    push_cast; linarith [a.1, a.2]
  · have hw : (0 : ℝ) < w := by exact_mod_cast h0
    refine ⟨(X - c) / w, ?_, by field_simp; ring⟩
    rw [abs_div, abs_of_pos hw, div_le_one hw]; exact a

theorem zero_Bd : (⟨0, 0, 0, 0, 0, 0, 0, 0⟩ : Acc).Bd 0 0 := by
  have : BP 0 0 0 := fun m => by simp [dig_zero]
  exact ⟨this, this, this, this⟩

theorem ang_diff {T tm : ℝ} {d : ℝ} (h : |T - tm| ≤ d) : |ang (T / 2 ^ 20) - ang (tm / 2 ^ 20)| ≤ 2 * (16 * d / 2 ^ 24) := by
  refine (lemma1_ang _ _).trans ?_
  rw [← sub_div, abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 20 by positivity)]
  have : |T - tm| / 2 ^ 20 ≤ d / 2 ^ 20 := by gcongr
  calc _ ≤ 2 * (d / 2 ^ 20) := by linarith
    _ = _ := by ring

end SquareCover.Sound
