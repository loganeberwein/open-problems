import SquareCover.Sound.AffBox
import SquareCover.Sound.Leaf3

/-! Lemmas for `boxS` (tilts `≤ 1/16`): the five functions and the loops in the two kinds of coordinates. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

/-- `1/(N + t²)` is concave while `4 t² ≤ N`. -/
theorem conc_inv {N a b : ℝ} (ha : 0 ≤ a) (hN : 4 * b ^ 2 < N) : ConvexOn ℝ (Icc a b) fun t => -(1 / (N + t ^ 2)) := by
  refine ⟨convex_Icc a b, fun x hx y hy p q hp hq h => ?_⟩
  simp only [smul_eq_mul]
  have x0 := ha.trans hx.1
  have y0 := ha.trans hy.1
  have b0 := x0.trans hx.2
  have x2 : x ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ x0 hx.2 2
  have y2 : y ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ y0 hy.2 2
  have N0 : 0 < N := lt_of_le_of_lt (by positivity) hN
  have a1 : 0 < N + x ^ 2 := by positivity
  have a2 : 0 < N + y ^ 2 := by positivity
  have a3 : 0 < N + (p * x + q * y) ^ 2 := by positivity
  have e : q = 1 - p := by linarith
  have xy : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
  have R : 0 ≤ N - (p * x ^ 2 - p * y ^ 2 + 2 * x * y + y ^ 2) := by
    have h1 : p * x ^ 2 ≤ p * b ^ 2 := mul_le_mul_of_nonneg_left x2 hp
    have h2 : q * y ^ 2 ≤ q * b ^ 2 := mul_le_mul_of_nonneg_left y2 hq
    rw [e] at h2; nlinarith
  have k := mul_nonneg (mul_nonneg (mul_nonneg hp hq) (sq_nonneg (x - y))) R
  have key : p * (1 / (N + x ^ 2)) + q * (1 / (N + y ^ 2)) ≤ 1 / (N + (p * x + q * y) ^ 2) := by
    rw [mul_one_div, mul_one_div, div_add_div _ _ a1.ne' a2.ne', div_le_div_iff₀ (mul_pos a1 a2) a3]
    subst e; nlinarith [k]
  linarith

theorem inv_mono {N x y : ℝ} (hN : 0 < N) (hx : 0 ≤ x) (h : x ≤ y) : -(1 / (N + x ^ 2)) ≤ -(1 / (N + y ^ 2)) :=
  neg_le_neg (one_div_le_one_div_of_le (by positivity) (by nlinarith))

theorem ConvexOn.conc {f : ℝ → ℝ} {a b : ℝ} (h : ConvexOn ℝ (Icc a b) f) {g : ℝ → ℝ} (e : ∀ t ∈ Icc a b, f t = -g t) : ConcaveOn ℝ (Icc a b) g := by
  have := (h.congr e).neg
  exact this.congr fun t _ => neg_neg _

/-- The five functions for tilts `≤ 1/16`. -/
theorem bent5 {ta tb : ℕ} (h1 : tb ≤ 65536) :
    Bent (fun t => 35184372088832 * t / (1099511627776 + t * t)) ta tb ∧
    Bent (fun t => 16777216 * (1099511627776 - t * t) / (1099511627776 + t * t)) ta tb ∧
    Bent (fun t => 8388608 * (1099511627776 + t * t) / (1099511627776 - t * t)) ta tb ∧
    Bent (fun t => 35184372088832 * t / (1099511627776 - t * t)) ta tb ∧
    Bent (fun t => 73786976294838206464 * (t * t) / ((1099511627776 - t * t) * (1099511627776 + t * t))) ta tb := by
  have a0 : (0 : ℝ) ≤ ta := Nat.cast_nonneg _
  have b1 : (tb : ℝ) ≤ 65536 := by exact_mod_cast h1
  have pos : ∀ t ∈ Icc (ta : ℝ) tb, 0 ≤ t ∧ t ^ 2 ≤ 4294967296 := fun t ht => by
    have t0 := a0.trans ht.1
    have := ht.2.trans b1
    exact ⟨t0, by nlinarith⟩
  have b2 : 4 * (tb : ℝ) ^ 2 < 1099511627776 := by
    have : (0 : ℝ) ≤ tb := Nat.cast_nonneg _
    nlinarith
  have cn := conc_inv (N := 1099511627776) a0 b2
  have cs := conv_mul_id a0 cn fun x hx y _ hxy => inv_mono (by norm_num) (pos x hx).1 hxy
  have cg := conv_inv_sub (N := 1099511627776) (conv_sq (ta : ℝ) tb) fun t ht => by have := (pos t ht).2; linarith
  have cm := conv_mul_id a0 cg fun x hx y hy hxy => by
    have h1 := (pos x hx).1
    have h2 := (pos y hy).2
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have c3 := conv_mul_id a0 (conv_sq (ta : ℝ) tb) fun x hx y _ hxy => pow_le_pow_left₀ (pos x hx).1 hxy 2
  have c4 := conv_mul_id a0 c3 fun x hx y _ hxy => by
    have h1 := (pos x hx).1
    exact mul_le_mul hxy (pow_le_pow_left₀ h1 hxy 2) (by positivity) (h1.trans hxy)
  have q4 : ∀ t ∈ Icc (ta : ℝ) tb, t * (t * t ^ 2) < 1208925819614629174706176 := fun t ht => by
    obtain ⟨h1, h2⟩ := pos t ht
    have : t * (t * t ^ 2) = t ^ 2 * t ^ 2 := by ring
    rw [this]; nlinarith [sq_nonneg t]
  have cK := conv_inv_sub (N := 1208925819614629174706176) c4 q4
  have mono4 : ∀ x ∈ Icc (ta : ℝ) tb, ∀ y ∈ Icc (ta : ℝ) tb, x ≤ y →
      1 / (1208925819614629174706176 - x * (x * x ^ 2)) ≤ 1 / (1208925819614629174706176 - y * (y * y ^ 2)) := fun x hx y hy hxy => by
    have h1 := (pos x hx).1
    refine one_div_le_one_div_of_le (sub_pos.2 (q4 y hy)) (sub_le_sub_left ?_ _)
    exact mul_le_mul hxy (mul_le_mul hxy (pow_le_pow_left₀ h1 hxy 2) (by positivity) (h1.trans hxy)) (by positivity) (h1.trans hxy)
  have cK1 := conv_mul_id a0 cK mono4
  have cK2 := conv_mul_id a0 cK1 fun x hx y hy hxy =>
    mul_le_mul hxy (mono4 x hx y hy hxy) (one_div_nonneg.2 (sub_nonneg.2 (q4 x hx).le)) ((pos x hx).1.trans hxy)
  refine ⟨.inr (ConvexOn.conc (conv_scale cs (c := 35184372088832) (by norm_num) 0 0) fun t ht => ?_),
    .inr (ConvexOn.conc (conv_scale cn (c := 36893488147419103232) (by norm_num) 0 16777216) fun t ht => ?_), .inl ?_, .inl ?_, .inl ?_⟩
  · have : 0 < 1099511627776 + t ^ 2 := by positivity
    have e : (1099511627776 : ℝ) + t * t = 1099511627776 + t ^ 2 := by ring
    rw [e]; field_simp; ring
  · have : 0 < 1099511627776 + t ^ 2 := by positivity
    have e : (1099511627776 : ℝ) + t * t = 1099511627776 + t ^ 2 := by ring
    rw [e]; field_simp; ring
  · refine (conv_scale cg (c := 18446744073709551616) (by norm_num) 0 (-8388608)).congr fun t ht => ?_
    have : (0 : ℝ) < 1099511627776 - t ^ 2 := by have := (pos t ht).2; linarith
    have e : (1099511627776 : ℝ) - t * t = 1099511627776 - t ^ 2 := by ring
    simp only; rw [e]; field_simp; ring
  · refine (conv_scale cm (c := 35184372088832) (by norm_num) 0 0).congr fun t ht => ?_
    have : (0 : ℝ) < 1099511627776 - t ^ 2 := by have := (pos t ht).2; linarith
    have e : (1099511627776 : ℝ) - t * t = 1099511627776 - t ^ 2 := by ring
    simp only; rw [e]; field_simp; ring
  · refine (conv_scale cK2 (c := 73786976294838206464) (by norm_num) 0 0).congr fun t ht => ?_
    have e : (1099511627776 - t * t) * (1099511627776 + t * t) = 1208925819614629174706176 - t * (t * t ^ 2) := by ring
    simp only; rw [e]; ring

/-! ### Lines -/

/-- The two frame conditions for a point of a line at distance `E` from the centre, height difference `D`. -/
def Fr (vert : Bool) (c s D E : ℝ) : Prop :=
  |D * c - cond vert (-1) 1 * E * s| < 8388608 ∧ |D * s + cond vert (-1) 1 * E * c| < 8388608

theorem Fr.dist {vert : Bool} {c s D E : ℝ} (h : Fr vert c s D E) (hc : 0 < c) (hs : 0 ≤ s) (h1 : c ^ 2 + s ^ 2 = 1) : |E| < 8388608 * (1 + s) := by
  obtain ⟨k1, k2⟩ := h
  have c1 : c ≤ 1 := by nlinarith [sq_nonneg s]
  have e : cond vert (-1) 1 * E = (D * s + cond vert (-1) 1 * E * c) * c - (D * c - cond vert (-1) 1 * E * s) * s := by
    linear_combination -(cond vert (-1) 1 * E) * h1
  rw [← sg_abs vert E, e]
  refine (abs_sub _ _).trans_lt ?_
  rw [abs_mul, abs_mul, abs_of_pos hc, abs_of_nonneg hs]
  have a1 := mul_lt_mul_of_pos_right k2 hc
  have a2 := mul_le_mul_of_nonneg_right k1.le hs
  nlinarith

theorem Fr.condM {vert : Bool} {c s Y E y : ℝ} (h : Fr vert c s (y - Y) E) (hc : 0 < c) : CondM vert (8388608 / c) (s / c * 16777216) Y E y := by
  obtain ⟨k1, _⟩ := h
  rw [abs_lt] at k1
  have e1 : ∀ σ : ℝ, σ * (s / c * 16777216 * E / 16777216) = σ * E * s / c := fun σ => by field_simp
  unfold CondM
  rw [e1]
  have a1 : y - Y < (8388608 + cond vert (-1) 1 * E * s) / c := by rw [lt_div_iff₀ hc]; linarith
  have a2 : (-8388608 + cond vert (-1) 1 * E * s) / c < y - Y := by rw [div_lt_iff₀ hc]; linarith
  rw [add_div] at a1 a2
  rw [neg_div] at a2
  exact ⟨by linarith, by linarith⟩

theorem Fr.condN {vert : Bool} {c s Y u y th : ℝ} {i : ℕ} (h : Fr vert c s (y - Y) (s * u + 12582912 - 4194304 * i)) (hc : 0 < c) (hs : 0 ≤ s)
    (ht : th * s = 8388608 * (1 - c)) :
    CondN vert (8388608 / c) (s / c * 16777216) (s * s / c * 16777216) (c * 16777216) th Y u i y := by
  obtain ⟨m1, m2⟩ := h.condM hc
  obtain ⟨_, k2⟩ := h
  rw [abs_lt] at k2
  have e : s / c * 16777216 * (s * u + 12582912 - 4194304 * (i : ℝ)) / 16777216 =
      s * s / c * 16777216 * u / 16777216 - s / c * 16777216 * ((i : ℝ) - 3) / 4 := by field_simp; ring
  rw [e] at m1 m2
  have e2 : c * 16777216 * u / 16777216 = c * u := by ring
  refine ⟨by linarith, by linarith, fun hi => ?_, fun hi => ?_⟩
  · rw [e2]
    by_contra g
    push Not at g
    have := mul_le_mul_of_nonneg_left g.le hs
    cases vert <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> subst hi <;> push_cast at k2 <;> nlinarith [k2.1, k2.2]
  · rw [e2]
    by_contra g
    push Not at g
    have := mul_le_mul_of_nonneg_left g.le hs
    cases vert <;> simp only [Bool.cond_true, Bool.cond_false] at * <;> subst hi <;> push_cast at k2 <;> nlinarith [k2.1, k2.2]

/-- Offset in the range that the coordinate covers. -/
def Rng (near : Bool) (s u : ℝ) : Prop := cond near (0 ≤ u ∧ u ≤ 9437184) (9437184 * s < u ∧ u < 4194304 - 9437184 * s)

/-- One family of lines, in either coordinate. -/
def linG (C W mi mj : ℕ) (vert near : Bool) (A2 B2 K Cc : En) (hm hh : ℕ) (al : Fm) (ral : ℕ) (c w : ℕ) (A : Acc) (k : Acc → Bool) : Bool :=
  match near with
  | true => Aff.linesN C W mi mj vert A2 B2 K Cc hm hh al ral (.ofNat c) w 5 A k
  | false => Aff.linesM C W mi mj vert A2 B2 al ral (.ofNat c) w 4 A k

theorem linG_sound {C W mi mj : ℕ} (hT : Tabs C W) {vert near : Bool} {A2 B2 K Cc : En} {hm hh : ℕ} {al : Fm} {ral : ℕ} {c w : ℕ} {k : Acc → Bool}
    {A : Acc} {b d : ℕ} (h : linG C W mi mj vert near A2 B2 K Cc hm hh al ral c w A k = true) (hA : A.Bd b d)
    (hb : b + 5 * 2 ^ 41 + 2 ^ 42 < 2 ^ 48) (hd : d + 5 * 2 ^ 37 + 2 ^ 37 < 2 ^ 48) :
    ∃ A', k A' = true ∧ A'.Bd (b + 5 * 2 ^ 41) (d + 5 * 2 ^ 37) ∧ ∀ ξ η t, Cube ξ η t → ∀ co s Y : ℝ, 0 < co → 0 ≤ s → s ≤ 1 / 8 → co ^ 2 + s ^ 2 = 1 →
      IsEnc A2 (8388608 / co) t → IsEnc B2 (s / co * 16777216) t → IsEnc K (s * s / co * 16777216) t → IsEnc Cc (co * 16777216) t →
      (hm + hh * t) * s = 8388608 * (1 - co) → Near al ral ξ η t Y → Rng near s (c + w * cond vert ξ η) →
      Out C W mi mj 0 8 A A' ξ η t fun i y => Fr vert co s (y - Y) (cond near s 1 * (c + w * cond vert ξ η) + 12582912 - 4194304 * i) := by
  have ex : ∀ (vert : Bool) (co s D E : ℝ), 0 < co → 0 ≤ s → co ^ 2 + s ^ 2 = 1 → Fr vert co s D E → -(8388608 * (1 + s)) < E ∧ E < 8388608 * (1 + s) :=
    fun _ _ _ _ _ a b c h => abs_lt.1 (h.dist a b c)
  cases near with
  | true =>
    obtain ⟨A', h1, h2, h3⟩ := linesN_sound hT 5 A b d le_rfl h hA hb hd
    refine ⟨A', h1, h2, fun ξ η t hq co s Y hc hs hs' h1 e1 e2 e3 e4 ht hY hr => (h3 ξ η t hq _ _ _ _ Y e1 e2 e3 e4 hY).extend (by norm_num) ?_⟩
    intro i hi y hy
    simp only [Rng, Bool.cond_true] at hr hy
    obtain ⟨g1, g2⟩ := ex _ _ _ _ _ hc hs h1 hy
    refine ⟨?_, ?_⟩
    · obtain ⟨U, hU⟩ : ∃ U : ℝ, U = (c : ℝ) + w * cond vert ξ η := ⟨_, rfl⟩
      rw [← hU] at g1 g2 hr
      have p0 : 0 ≤ s * U := mul_nonneg hs hr.1
      have p1 : s * U ≤ s * 9437184 := mul_le_mul_of_nonneg_left hr.2 hs
      constructor
      · by_contra q
        have : i = 0 := by omega
        subst this; push_cast at g2; linarith
      · by_contra q
        have : (6 : ℝ) ≤ i := by exact_mod_cast (show 6 ≤ i by omega)
        linarith
    · exact Fr.condN hy hc hs ht
  | false =>
    obtain ⟨A', h1, h2, h3⟩ := linesM_sound hT 4 A b d h hA (by omega) (by omega)
    refine ⟨A', h1, ⟨h2.o.mono (by omega), h2.x.mono (by omega), h2.y.mono (by omega), h2.t.mono (by omega)⟩,
      fun ξ η t hq co s Y hc hs hs' h1 e1 e2 e3 e4 ht hY hr => (h3 ξ η t hq _ _ Y e1 e2 hY).extend (by norm_num) ?_⟩
    intro i hi y hy
    simp only [Rng, Bool.cond_false, one_mul] at hr hy
    obtain ⟨g1, g2⟩ := ex _ _ _ _ _ hc hs h1 hy
    have e : (c : ℝ) + w * cond vert ξ η + 12582912 - 4194304 * (i : ℝ) = c + 12582912 - 4194304 * i + w * cond vert ξ η := by ring
    refine ⟨?_, ?_⟩
    · constructor
      · by_contra q
        have : (i : ℝ) ≤ 1 := by exact_mod_cast (show i ≤ 1 by omega)
        linarith [hr.1]
      · by_contra q
        have : (6 : ℝ) ≤ i := by exact_mod_cast (show 6 ≤ i by omega)
        linarith [hr.2]
    · rw [e] at hy
      have := hy.condM hc
      simpa only [Int.ofNat_eq_natCast, Int.cast_natCast] using this

theorem lin1_eq {T : Aff.Tab} {vert near : Bool} {A2 B2 K Cc : En} {hm hh : ℕ} {al : Fm} {ral c w : ℕ} {A : Acc} {k : Acc → Bool} :
    Aff.lin1 T vert near A2 B2 K Cc hm hh al ral c w A k =
      linG (cond vert T.CV T.CH) (cond vert T.WV T.WH) (cond vert 40 1) (cond vert 1 40) vert near A2 B2 K Cc hm hh al ral c w A k := by
  cases vert <;> cases near <;> rfl

/-- A coordinate of the centre: the form is right up to its error, for all points of the box. -/
theorem crd_sound {near isx : Bool} {Sn : En} {c w : ℕ} {k : Fm → ℕ → Bool} (h : Aff.crd near isx Sn c w k = true) :
    ∃ (f : Fm) (r : ℕ), k f r = true ∧ ∀ ξ η t s : ℝ, Cube ξ η t → IsEnc Sn (s * 16777216) t →
      Near f r ξ η t (cond near s 1 * (c + w * cond isx ξ η)) := by
  cases near with
  | false =>
    cases isx <;> refine ⟨_, _, h, fun ξ η t s _ _ => ?_⟩ <;> unfold Near Fm.ev <;> simp only [Bool.cond_false, Bool.cond_true, Int.ofNat_eq_natCast] <;>
      push_cast <;> rw [abs_le] <;> constructor <;> linarith
  | true =>
    obtain ⟨a, x, t, r, h, H⟩ := prod_sound h
    cases isx <;> refine ⟨_, _, h, fun ξ η t s hq e => ?_⟩
    · have := H _ η t e hq.2.1 hq.2.2
      unfold Near Fm.ev; simp only [Bool.cond_false, Bool.cond_true]
      convert this using 2; push_cast [Int.ofNat_eq_natCast]; ring
    · have := H _ ξ t e hq.1 hq.2.2
      unfold Near Fm.ev; simp only [Bool.cond_true]
      convert this using 2; push_cast [Int.ofNat_eq_natCast]; ring

/-- Distance of the centre from the constant term. -/
theorem Near.off {f : Fm} {r : ℕ} {ξ η t X : ℝ} (h : Near f r ξ η t X) (hq : Cube ξ η t) : |X - f.a| ≤ ((f.S + r : ℕ) : ℝ) := by
  have m : ∀ (z : ℤ) (y : ℝ), |y| ≤ 1 → |(z : ℝ) * y| ≤ (z.natAbs : ℝ) := fun z y hy => by
    rw [abs_mul, Nat.cast_natAbs, Int.cast_abs]; exact mul_le_of_le_one_right (abs_nonneg _) hy
  have a := abs_le.1 (m f.x ξ hq.1)
  have b := abs_le.1 (m f.y η hq.2.1)
  have c := abs_le.1 (m f.t t hq.2.2)
  unfold Near Fm.ev at h
  have h := abs_le.1 h
  unfold Fm.S
  push_cast
  rw [abs_le]; constructor <;> linarith [a.1, a.2, b.1, b.2, c.1, c.2, h.1, h.2]

end SquareCover.Sound
