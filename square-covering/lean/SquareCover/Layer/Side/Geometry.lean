/-
  From the vertex conditions to the measure: for a unit square of tilt `(c, s)` close to the tilt of
  `g`, the mass of the lines plus the area above height `3/2` is at most `1`.
-/
import SquareCover.Layer.Side.Real
import SquareCover.Layer.Measure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

namespace SquareCover.Layer.Side

open MeasureTheory Set
open scoped Interval

/-! ### The line measure along one side -/

/-- Lines orthogonal to the side, at every integer. -/
noncomputable def nuV : Measure (ℝ × ℝ) :=
  Measure.sum fun x : ℤ =>
    (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), t)).sum

/-- Full lines parallel to the side. -/
noncomputable def nuH : Measure (ℝ × ℝ) :=
  (layerW.map fun d => ((d.2 : ENNReal) / 10000) •
    (volume : Measure ℝ).map fun t => (t, (d.1 : ℝ) / 4)).sum

noncomputable def nu : Measure (ℝ × ℝ) := nuV + nuH

/-- The line measure together with the area above height `3/2`. -/
noncomputable def mu : Measure (ℝ × ℝ) := nu + volume.restrict {p | (3 / 2 : ℝ) ≤ p.2}

/-- The vertex conditions of one angle. -/
def Vertex (g : Sq) : Prop := ∀ t, -(g.s * g.a) ≤ t → t ≤ 1 - g.s * g.a → ∀ y,
  g.lines (decide (t ≤ g.c * g.a - 1)) t y ≤ 10000 * g.area (3 / 2 - g.off - y)

/-! ### A tilted square seen from its lowest vertex -/

theorem mem_iff {a c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) (z p : ℝ × ℝ) (x' h : ℝ)
    (hx : p.1 = z.1 - a * (c - s) / 2 + x') (hy : p.2 = z.2 - a * (c + s) / 2 + h) :
    p ∈ openSq a z c s ↔ (0 < x' * c + h * s ∧ x' * c + h * s < a) ∧
      (0 < h * c - x' * s ∧ h * c - x' * s < a) := by
  have eu : uc z c s p = x' * c + h * s - a / 2 := by
    unfold uc; rw [hx, hy]; linear_combination (-(a / 2)) * hu
  have ev : vc z c s p = h * c - x' * s - a / 2 := by
    unfold vc; rw [hx, hy]; linear_combination (-(a / 2)) * hu
  simp only [openSq, mem_ofPred_eq, eu, ev, abs_lt]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3, h4⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith

variable {g : Sq}

theorem lo_eq (G : g.Good) (t : ℝ) : g.lo t = max (-(g.c / g.s) * t) (g.s / g.c * t) := by
  have p : 0 < g.s / g.c := div_pos G.s0 G.c0
  have q : 0 < g.c / g.s := div_pos G.c0 G.s0
  unfold Sq.lo
  split_ifs with h
  · rw [max_eq_left]
    have := mul_nonpos_of_nonneg_of_nonpos p.le h
    have := mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 q.le) h
    linarith
  · rw [max_eq_right]
    have h' := (not_le.1 h).le
    have := mul_nonneg p.le h'
    have := mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 q.le) h'
    linarith

theorem hi_eq (G : g.Good) (t : ℝ) :
    g.hi t = min ((g.a - t * g.c) / g.s) ((g.a + t * g.s) / g.c) := by
  have s0 := G.s0
  have c0 := G.c0
  have u := G.unit
  have key : (g.a - t * g.c) / g.s - (g.a + t * g.s) / g.c = (g.tp - t) / (g.s * g.c) := by
    unfold Sq.tp
    field_simp
    linear_combination (-t) * u
  have at_tp : g.hi t = if t ≤ g.tp then (g.a + t * g.s) / g.c else (g.a - t * g.c) / g.s := by
    unfold Sq.hi Sq.T Sq.tp
    split_ifs
    · field_simp
      linear_combination g.a * u
    · field_simp
      linear_combination g.a * u
  rw [at_tp]
  split_ifs with h
  · rw [min_eq_right]
    have : 0 ≤ (g.tp - t) / (g.s * g.c) := div_nonneg (by linarith) (mul_pos s0 c0).le
    linarith
  · rw [min_eq_left]
    have : (g.tp - t) / (g.s * g.c) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by linarith [not_le.1 h]) (mul_pos s0 c0).le
    linarith

theorem lo_le_hi (G : g.Good) {t : ℝ} (t1 : -(g.s * g.a) ≤ t) (t2 : t ≤ g.c * g.a) :
    g.lo t ≤ g.hi t := by
  have s0 := G.s0
  have c0 := G.c0
  have u := G.unit
  have a0 := G.a0
  have et : t * g.c ^ 2 + t * g.s ^ 2 = t := by linear_combination t * u
  rw [lo_eq G, hi_eq G]
  refine max_le (le_min ?_ ?_) (le_min ?_ ?_)
  · rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_div_iff_of_pos_right s0]
    nlinarith
  · rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_le_div_iff₀ s0 c0]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_div_iff₀ c0 s0]
    nlinarith
  · rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right c0]
    nlinarith

theorem lines_mem {c s a x' h : ℝ} (s0 : 0 < s) (c0 : 0 < c)
    (m : (0 < x' * c + h * s ∧ x' * c + h * s < a) ∧ (0 < h * c - x' * s ∧ h * c - x' * s < a)) :
    (-(c / s) * x' < h ∧ s / c * x' < h) ∧ (h < (a - x' * c) / s ∧ h < (a + x' * s) / c) := by
  obtain ⟨⟨m1, m2⟩, m3, m4⟩ := m
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · rw [neg_mul, div_mul_eq_mul_div, ← neg_div, div_lt_iff₀ s0]; linarith
  · rw [div_mul_eq_mul_div, div_lt_iff₀ c0]; linarith
  · rw [lt_div_iff₀ s0]; linarith
  · rw [lt_div_iff₀ c0]; linarith

/-! ### Upper bound for the lines -/

theorem length_le (A B l : ℝ) (h : A ≤ B) :
    volume (Icc A B ∩ Icc l (l + 1 / 4)) ≤ ENNReal.ofReal (cl B l - cl A l) := by
  rw [Icc_inter_Icc, Real.volume_Icc]
  refine ENNReal.ofReal_le_ofReal_iff' .. |>.2 ?_
  have mono : cl A l ≤ cl B l :=
    max_le_max le_rfl (min_le_min (by linarith) le_rfl)
  rcases le_or_gt (min B (l + 1 / 4) - max A l) 0 with h0 | h0
  · exact Or.inr h0
  refine Or.inl ?_
  have h1 : max A l < min B (l + 1 / 4) := by linarith
  have a1 : A < l + 1 / 4 := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le h1 (min_le_right _ _))
  have b1 : l < B := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le h1 (min_le_left _ _))
  have eA : cl A l = max A l - l := by
    unfold cl
    rw [min_eq_left (by linarith)]
    rcases le_total A l with c | c
    · rw [max_eq_left (by linarith), max_eq_right c, sub_self]
    · rw [max_eq_right (by linarith), max_eq_left c]
  have eB : cl B l = min B (l + 1 / 4) - l := by
    unfold cl
    rcases le_total B (l + 1 / 4) with c | c
    · rw [min_eq_left (by linarith), min_eq_left c, max_eq_right (by linarith)]
    · rw [min_eq_right (by linarith), min_eq_right c, max_eq_right (by linarith)]
      ring
  rw [eA, eB]; linarith

theorem lineW_sum (A B : ℝ) (h : A ≤ B) (S : Set (ℝ × ℝ)) (x : ℝ)
    (hS : ∀ t, ((x, t) : ℝ × ℝ) ∈ S → t ∈ Icc A B) (hm : MeasurableSet S) :
    (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => (x, t)).sum S
      ≤ ENNReal.ofReal ((LamR B - LamR A) / 10000) := by
  have mono : ∀ l, 0 ≤ cl B l - cl A l := fun l =>
    sub_nonneg.2 (max_le_max le_rfl (min_le_min (by linarith) le_rfl))
  have one : ∀ (w : ℕ) (i : ℝ), seg w (i / 4) ((i + 1) / 4) (fun t => (x, t)) S
      ≤ ENNReal.ofReal ((w : ℝ) * (cl B (i / 4) - cl A (i / 4)) / 10000) := by
    intro w i
    have mf : Measurable fun t : ℝ => ((x, t) : ℝ × ℝ) := measurable_const.prodMk measurable_id
    rw [seg, _root_.smul_apply, Measure.map_apply mf hm, Measure.restrict_apply (mf hm),
      smul_eq_mul]
    have sub : (fun t : ℝ => ((x, t) : ℝ × ℝ)) ⁻¹' S ∩ Icc (i / 4) ((i + 1) / 4)
        ⊆ Icc A B ∩ Icc (i / 4) (i / 4 + 1 / 4) := by
      rintro t ⟨t1, t2⟩
      refine ⟨hS t t1, ?_⟩
      rwa [show i / 4 + 1 / 4 = (i + 1) / 4 by ring]
    refine (mul_le_mul_right ((measure_mono sub).trans (length_le A B _ h)) _).trans (le_of_eq ?_)
    rw [show (w : ℝ) * (cl B (i / 4) - cl A (i / 4)) / 10000
        = ((w : ℝ) / 10000) * (cl B (i / 4) - cl A (i / 4)) by ring,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
      ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
  have e : (LamR B - LamR A) / 10000
      = (6756 : ℕ) * (cl B ((0 : ℕ) / 4) - cl A ((0 : ℕ) / 4)) / 10000
        + ((6438 : ℕ) * (cl B ((1 : ℕ) / 4) - cl A ((1 : ℕ) / 4)) / 10000
        + ((3662 : ℕ) * (cl B ((2 : ℕ) / 4) - cl A ((2 : ℕ) / 4)) / 10000
        + ((5000 : ℕ) * (cl B ((3 : ℕ) / 4) - cl A ((3 : ℕ) / 4)) / 10000
        + (6816 : ℕ) * (cl B ((4 : ℕ) / 4) - cl A ((4 : ℕ) / 4)) / 10000))) := by
    unfold LamR
    rw [show ((0 : ℕ) : ℝ) / 4 = 0 by norm_num, show ((1 : ℕ) : ℝ) / 4 = 1 / 4 by norm_num,
      show ((2 : ℕ) : ℝ) / 4 = 1 / 2 by norm_num, show ((3 : ℕ) : ℝ) / 4 = 3 / 4 by norm_num,
      show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num]
    push_cast; ring
  have nn : ∀ (w : ℕ) (l : ℝ), 0 ≤ (w : ℝ) * (cl B l - cl A l) / 10000 := fun w l =>
    div_nonneg (mul_nonneg (Nat.cast_nonneg _) (mono l)) (by norm_num)
  rw [e, ENNReal.ofReal_add (nn _ _) (add_nonneg (nn _ _) (add_nonneg (nn _ _)
      (add_nonneg (nn _ _) (nn _ _)))),
    ENNReal.ofReal_add (nn _ _) (add_nonneg (nn _ _) (add_nonneg (nn _ _) (nn _ _))),
    ENNReal.ofReal_add (nn _ _) (add_nonneg (nn _ _) (nn _ _)),
    ENNReal.ofReal_add (nn _ _) (nn _ _)]
  simp only [lineW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, _root_.add_apply,
    Measure.coe_zero, Pi.zero_apply, add_zero]
  exact add_le_add (one _ _) (add_le_add (one _ _) (add_le_add (one _ _)
    (add_le_add (one _ _) (one _ _))))

theorem openSq_measurable (a : ℝ) (z : ℝ × ℝ) (c s : ℝ) : MeasurableSet (openSq a z c s) := by
  have hu : Continuous fun p : ℝ × ℝ => uc z c s p := by unfold uc; fun_prop
  have hv : Continuous fun p : ℝ × ℝ => vc z c s p := by unfold vc; fun_prop
  have : IsOpen ({p : ℝ × ℝ | |uc z c s p| < a / 2} ∩ {p | |vc z c s p| < a / 2}) :=
    (isOpen_lt hu.abs continuous_const).inter (isOpen_lt hv.abs continuous_const)
  exact this.measurableSet

theorem nu_le (G : g.Good) (z : ℝ × ℝ) (t y : ℝ) (X : ℤ)
    (ht : t = X - (z.1 - g.a * (g.c - g.s) / 2)) (hy : y = z.2 - g.a * (g.c + g.s) / 2)
    (t1 : -(g.s * g.a) ≤ t) (t2 : t ≤ 1 - g.s * g.a) (wide : g.a * (g.c + g.s) < 2) :
    nu (openSq g.a z g.c g.s)
      ≤ ENNReal.ofReal (g.lines (decide (t ≤ g.c * g.a - 1)) t y / 10000) := by
  have s0 := G.s0
  have c0 := G.c0
  have u := G.unit
  have a0 := G.a0
  set S := openSq g.a z g.c g.s with hS
  have mS : MeasurableSet S := openSq_measurable _ _ _ _
  set x0 := z.1 - g.a * (g.c - g.s) / 2 with hx0
  have key : ∀ (p : ℝ × ℝ), p ∈ S →
      (-(g.s * g.a) < p.1 - x0 ∧ p.1 - x0 < g.c * g.a) ∧
      (y + g.lo (p.1 - x0) ≤ p.2 ∧ p.2 ≤ y + g.hi (p.1 - x0)) := by
    intro p hp
    have m := (mem_iff (a := g.a) u z p (p.1 - x0) (p.2 - y) (by rw [← hx0]; ring)
      (by rw [hy]; ring)).1 hp
    obtain ⟨⟨l1, l2⟩, h1, h2⟩ := lines_mem s0 c0 m
    obtain ⟨⟨m1, m2⟩, m3, m4⟩ := m
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · have e : p.1 - x0 = (p.1 - x0) * g.c * g.c + (p.1 - x0) * g.s * g.s := by
        linear_combination (-(p.1 - x0)) * u
      nlinarith [mul_lt_mul_of_pos_right m1 c0, mul_lt_mul_of_pos_right m4 s0]
    · have e : p.1 - x0 = (p.1 - x0) * g.c * g.c + (p.1 - x0) * g.s * g.s := by
        linear_combination (-(p.1 - x0)) * u
      nlinarith [mul_lt_mul_of_pos_right m2 c0, mul_lt_mul_of_pos_right m3 s0]
    · have := max_lt l1 l2
      rw [← lo_eq G] at this
      linarith
    · have := lt_min h1 h2
      rw [← hi_eq G] at this
      linarith
  -- vertical lines
  have vert : ∀ x : ℤ, x ≠ X → x ≠ X + 1 →
      (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), t)).sum S = 0 := by
    intro x n0 n1
    have out : ∀ h : ℝ, ((x : ℝ), h) ∉ S := by
      intro h hm
      obtain ⟨⟨a1, a2⟩, _⟩ := key _ hm
      dsimp only at a1 a2
      rcases lt_trichotomy x X with c | c | c
      · have : (x : ℝ) + 1 ≤ X := by exact_mod_cast c
        linarith
      · exact n0 c
      · have : (X : ℝ) + 2 ≤ x := by exact_mod_cast (show X + 2 ≤ x by omega)
        nlinarith
    have := lineW_sum 0 0 le_rfl S x (fun h hm => (out h hm).elim) mS
    simpa using this
  have at_ : ∀ (x : ℤ) (t' : ℝ), t' = x - x0 → -(g.s * g.a) ≤ t' → t' ≤ g.c * g.a →
      (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), t)).sum S
        ≤ ENNReal.ofReal (g.vline t' y / 10000) := by
    intro x t' e a b
    refine lineW_sum (y + g.lo t') (y + g.hi t') (by linarith [lo_le_hi G a b]) S x
      (fun h hm => ?_) mS
    have := (key _ hm).2
    rw [e]
    exact this
  have vnn : ∀ t', -(g.s * g.a) ≤ t' → t' ≤ g.c * g.a → 0 ≤ g.vline t' y := by
    intro t' a b
    have le := lo_le_hi G a b
    have mono : ∀ l, cl (y + g.lo t') l ≤ cl (y + g.hi t') l := fun l =>
      max_le_max le_rfl (min_le_min (by linarith) le_rfl)
    unfold Sq.vline LamR
    linarith [mono 0, mono (1 / 4), mono (1 / 2), mono (3 / 4), mono 1]
  have tac : t ≤ g.c * g.a := by
    have : 1 - g.s * g.a ≤ g.c * g.a := by
      have := G.csum
      have := mul_le_mul_of_nonneg_left G.a1 (add_pos c0 s0).le
      nlinarith
    linarith
  have V : nuV S ≤ ENNReal.ofReal
      ((g.vline t y + if decide (t ≤ g.c * g.a - 1) then g.vline (t + 1) y else 0) / 10000) := by
    rw [nuV, Measure.sum_apply _ mS, tsum_eq_sum (s := {X, X + 1}) (fun x hx => by
      rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      exact vert x hx.1 hx.2), Finset.sum_pair (by omega)]
    have A := at_ X t ht t1 tac
    by_cases two : t ≤ g.c * g.a - 1
    · rw [decide_eq_true two, if_pos rfl, add_div,
        ENNReal.ofReal_add (div_nonneg (vnn t t1 tac) (by norm_num))
          (div_nonneg (vnn (t + 1) (by linarith) (by linarith)) (by norm_num))]
      refine add_le_add A (at_ (X + 1) (t + 1) ?_ (by linarith) (by linarith))
      rw [ht]; push_cast; ring
    · rw [decide_eq_false two, if_neg Bool.false_ne_true, add_zero]
      have z0 : (lineW.map fun d =>
          seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => (((X + 1 : ℤ) : ℝ), t)).sum S = 0 := by
        have out : ∀ h : ℝ, (((X + 1 : ℤ) : ℝ), h) ∉ S := by
          intro h hm
          obtain ⟨⟨_, a2⟩, _⟩ := key _ hm
          dsimp only at a2
          push_cast at a2
          exact two (by linarith)
        have := lineW_sum 0 0 le_rfl S _ (fun h hm => (out h hm).elim) mS
        simpa using this
      rw [z0, add_zero]; exact A
  -- horizontal lines
  have hor : ∀ h : ℝ, (volume : Measure ℝ).map (fun x => ((x, h) : ℝ × ℝ)) S
      ≤ ENNReal.ofReal (g.wid (h - y)) := by
    intro h
    have mf : Measurable fun x : ℝ => ((x, h) : ℝ × ℝ) := measurable_id.prodMk measurable_const
    rw [Measure.map_apply mf mS]
    set v := h - y with hv
    have sub : (fun x : ℝ => ((x, h) : ℝ × ℝ)) ⁻¹' S
        ⊆ Icc (x0 + max (-(v * g.s) / g.c) ((v * g.c - g.a) / g.s))
          (x0 + min (v * g.c / g.s) ((g.a - v * g.s) / g.c)) := by
      intro x hx
      have m := (mem_iff (a := g.a) u z (x, h) (x - x0) v (by rw [← hx0]; ring)
        (by rw [hv, hy]; ring)).1 hx
      obtain ⟨⟨m1, m2⟩, m3, m4⟩ := m
      have a1 : -(v * g.s) / g.c ≤ x - x0 := by rw [div_le_iff₀ c0]; linarith
      have a2 : (v * g.c - g.a) / g.s ≤ x - x0 := by rw [div_le_iff₀ s0]; linarith
      have a3 : x - x0 ≤ v * g.c / g.s := by rw [le_div_iff₀ s0]; linarith
      have a4 : x - x0 ≤ (g.a - v * g.s) / g.c := by rw [le_div_iff₀ c0]; linarith
      constructor
      · have := max_le a1 a2; linarith
      · have := le_min a3 a4; linarith
    refine (measure_mono sub).trans ?_
    rw [Real.volume_Icc]
    refine ENNReal.ofReal_le_ofReal ?_
    have sc0 := G.sc0
    have d1 : v * g.c / g.s - -(v * g.s) / g.c = v / g.sc := by
      unfold Sq.sc; field_simp; linear_combination v * u
    have d2 : v * g.c / g.s - (v * g.c - g.a) / g.s = g.a / g.s := by
      field_simp; ring
    have d3 : (g.a - v * g.s) / g.c - -(v * g.s) / g.c = g.a / g.c := by
      field_simp; ring
    have d4 : (g.a - v * g.s) / g.c - (v * g.c - g.a) / g.s = (g.T - v) / g.sc := by
      unfold Sq.sc Sq.T; field_simp; linear_combination (-v) * u
    have acs : g.a / g.c ≤ g.a / g.s := div_le_div_of_nonneg_left a0.le s0 G.sc_le
    refine le_trans ?_ (le_max_right _ _)
    refine le_min (le_min ?_ ?_) ?_
    · have := min_le_left (v * g.c / g.s) ((g.a - v * g.s) / g.c)
      have := le_max_left (-(v * g.s) / g.c) ((v * g.c - g.a) / g.s)
      linarith
    · have := min_le_right (v * g.c / g.s) ((g.a - v * g.s) / g.c)
      have := le_max_left (-(v * g.s) / g.c) ((v * g.c - g.a) / g.s)
      linarith
    · have := min_le_right (v * g.c / g.s) ((g.a - v * g.s) / g.c)
      have := le_max_right (-(v * g.s) / g.c) ((v * g.c - g.a) / g.s)
      linarith
  have wnn : ∀ v, 0 ≤ g.wid v := fun v => le_max_left _ _
  have H : nuH S ≤ ENNReal.ofReal (g.hmass y / 10000) := by
    have one : ∀ (w : ℕ) (j : ℝ),
        (((w : ENNReal) / 10000) • (volume : Measure ℝ).map fun t => (t, j / 4)) S
          ≤ ENNReal.ofReal ((w : ℝ) * g.wid (j / 4 - y) / 10000) := by
      intro w j
      rw [_root_.smul_apply, smul_eq_mul]
      refine (mul_le_mul_right (hor _) _).trans (le_of_eq ?_)
      rw [show (w : ℝ) * g.wid (j / 4 - y) / 10000 = ((w : ℝ) / 10000) * g.wid (j / 4 - y) by ring,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos (by norm_num),
        ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat]
    have e : g.hmass y / 10000
        = (4188 : ℕ) * g.wid ((0 : ℕ) / 4 - y) / 10000
          + ((348 : ℕ) * g.wid ((3 : ℕ) / 4 - y) / 10000
          + ((2068 : ℕ) * g.wid ((4 : ℕ) / 4 - y) / 10000
          + (1228 : ℕ) * g.wid ((5 : ℕ) / 4 - y) / 10000)) := by
      unfold Sq.hmass
      rw [show ((0 : ℕ) : ℝ) / 4 = 0 by norm_num, show ((3 : ℕ) : ℝ) / 4 = 3 / 4 by norm_num,
        show ((4 : ℕ) : ℝ) / 4 = 1 by norm_num, show ((5 : ℕ) : ℝ) / 4 = 5 / 4 by norm_num]
      push_cast; ring
    have nn : ∀ (w : ℕ) (v : ℝ), 0 ≤ (w : ℝ) * g.wid v / 10000 := fun w v =>
      div_nonneg (mul_nonneg (Nat.cast_nonneg _) (wnn v)) (by norm_num)
    rw [e, ENNReal.ofReal_add (nn _ _) (add_nonneg (nn _ _) (add_nonneg (nn _ _) (nn _ _))),
      ENNReal.ofReal_add (nn _ _) (add_nonneg (nn _ _) (nn _ _)),
      ENNReal.ofReal_add (nn _ _) (nn _ _)]
    simp only [nuH, layerW, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      _root_.add_apply, Measure.coe_zero, Pi.zero_apply, add_zero]
    exact add_le_add (one _ _) (add_le_add (one _ _) (add_le_add (one _ _) (one _ _)))
  have hm0 : 0 ≤ g.hmass y := by
    unfold Sq.hmass
    linarith [wnn (0 - y), wnn (3 / 4 - y), wnn (1 - y), wnn (5 / 4 - y)]
  have v0 : 0 ≤ g.vline t y + if decide (t ≤ g.c * g.a - 1) then g.vline (t + 1) y else 0 := by
    refine add_nonneg (vnn t t1 tac) ?_
    split_ifs with two
    · have := of_decide_eq_true two
      exact vnn _ (by linarith) (by linarith)
    · exact le_rfl
  rw [nu, _root_.add_apply, Sq.lines, add_div, ENNReal.ofReal_add (div_nonneg v0 (by norm_num))
    (div_nonneg hm0 (by norm_num))]
  exact add_le_add V H

/-! ### Lower bound for the area -/

theorem integral_width (G : g.Good) {m : ℝ} (m0 : 0 ≤ m) (mT : m ≤ g.Ts) :
    ∫ v in (0 : ℝ)..m, min (min (v / g.sc) (g.sig / g.c)) ((g.Ts - v) / g.sc) = g.area m := by
  have s0 := G.s0
  have c0 := G.c0
  have sc0 := G.sc0
  have ss0 := G.ss0
  have le := G.ss_le
  have sig0 := G.sig0
  set W := fun v : ℝ => min (min (v / g.sc) (g.sig / g.c)) ((g.Ts - v) / g.sc) with hW
  have cW : Continuous W := by rw [hW]; fun_prop
  have ii : ∀ a b : ℝ, IntervalIntegrable W volume a b := fun a b => cW.intervalIntegrable a b
  have eq1 : g.sig / g.c = g.ss / g.sc := by unfold Sq.ss Sq.sc; field_simp
  have T2 : g.Ts = g.ss + g.scn := rfl
  have dv : ∀ p q : ℝ, p ≤ q → p / g.sc ≤ q / g.sc := fun p q c =>
    div_le_div_of_nonneg_right c sc0.le
  have r1 : ∀ v, v ≤ g.ss → W v = v / g.sc := by
    intro v hv
    simp only [hW, eq1]
    rw [min_eq_left (dv _ _ hv), min_eq_left (dv _ _ (by linarith))]
  have r2 : ∀ v, g.ss ≤ v → v ≤ g.scn → W v = g.sig / g.c := by
    intro v h1 h2
    simp only [hW, eq1]
    rw [min_eq_right (dv _ _ h1), min_eq_left (dv _ _ (by linarith))]
  have r3 : ∀ v, g.scn ≤ v → W v = (g.Ts - v) / g.sc := by
    intro v hv
    simp only [hW, eq1]
    refine min_eq_right (le_min (dv _ _ (by linarith)) (dv _ _ (by linarith)))
  have I1 : ∀ b, 0 ≤ b → b ≤ g.ss → ∫ v in (0 : ℝ)..b, W v = b ^ 2 / (2 * g.sc) := by
    intro b b0 b1
    rw [intervalIntegral.integral_congr (g := fun v => v / g.sc) fun v hv => ?_]
    · rw [intervalIntegral.integral_div, integral_id]; ring
    rw [uIcc_of_le b0] at hv
    exact r1 v (hv.2.trans b1)
  have I2 : ∀ b, g.ss ≤ b → b ≤ g.scn → ∫ v in (0 : ℝ)..b, W v
      = g.ss ^ 2 / (2 * g.sc) + (b - g.ss) * g.sig / g.c := by
    intro b b0 b1
    rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 g.ss) (ii g.ss b),
      I1 _ ss0.le le_rfl,
      intervalIntegral.integral_congr (g := fun _ => g.sig / g.c) fun v hv => ?_]
    · rw [intervalIntegral.integral_const, smul_eq_mul]; ring
    rw [uIcc_of_le b0] at hv
    exact r2 v hv.1 (hv.2.trans b1)
  show ∫ v in (0 : ℝ)..m, W v = g.area m
  unfold Sq.area
  split_ifs with h1 h2 h3 h4
  · rw [le_antisymm h1 m0, intervalIntegral.integral_same]
  all_goals
    have I3 : ∀ b, g.scn ≤ b → b ≤ g.Ts → ∫ v in (0 : ℝ)..b, W v
        = g.sig ^ 2 - (g.Ts - b) ^ 2 / (2 * g.sc) := by
      intro b b0 b1
      rw [← intervalIntegral.integral_add_adjacent_intervals (ii 0 g.scn) (ii g.scn b),
        I2 _ le le_rfl,
        intervalIntegral.integral_congr (g := fun v => (g.Ts - v) / g.sc) fun v hv => ?_]
      · rw [intervalIntegral.integral_div, intervalIntegral.integral_sub
          intervalIntegrable_const intervalIntegral.intervalIntegrable_id,
          intervalIntegral.integral_const, integral_id, smul_eq_mul, T2]
        unfold Sq.ss Sq.scn Sq.sc
        field_simp
        ring
      rw [uIcc_of_le b0] at hv
      exact r3 v hv.1
  · have e : m = g.Ts := le_antisymm mT h2
    rw [e, I3 _ (by linarith) le_rfl]; simp
  · exact I1 m m0 h3
  · exact I2 m (not_le.1 h3).le h4
  · exact I3 m (not_le.1 h4).le mT

theorem area_le (G : g.Good) (z : ℝ × ℝ) (y : ℝ) (hy : y = z.2 - g.a * (g.c + g.s) / 2) :
    ENNReal.ofReal (g.area (3 / 2 - g.off - y))
      ≤ volume (openSq g.sig z g.c g.s ∩ {p | p.2 < 3 / 2}) := by
  have s0 := G.s0
  have c0 := G.c0
  have u := G.unit
  have sc0 := G.sc0
  have sig0 := G.sig0
  set Z := 3 / 2 - g.off - y with hZ
  rcases le_or_gt Z 0 with z0 | z0
  · rw [Sq.area, if_pos z0, ENNReal.ofReal_zero]; exact zero_le
  have Ts0 : 0 < g.Ts := add_pos G.ss0 (lt_of_lt_of_le G.ss0 G.ss_le)
  set m := min Z g.Ts with hm
  have m0 : 0 < m := lt_min z0 Ts0
  have am : g.area Z = g.area m := by
    rcases le_total Z g.Ts with c | c
    · rw [hm, min_eq_left c]
    · rw [hm, min_eq_right c]
      unfold Sq.area
      rw [if_neg (not_le.2 z0), if_pos c, if_neg (not_le.2 Ts0), if_pos le_rfl]
  set yl := z.2 - g.sig * (g.c + g.s) / 2 with hyl
  have yle : yl = y + g.off := by rw [hyl, hy]; unfold Sq.off; ring
  set x0 := z.1 - g.sig * (g.c - g.s) / 2 with hx0
  set W := fun v : ℝ => min (min (v / g.sc) (g.sig / g.c)) ((g.Ts - v) / g.sc) with hW
  have cW : Continuous W := by rw [hW]; fun_prop
  set A := openSq g.sig z g.c g.s ∩ {p : ℝ × ℝ | p.2 < 3 / 2} with hA
  have mA : MeasurableSet A :=
    (openSq_measurable _ _ _ _).inter (measurableSet_lt measurable_snd measurable_const)
  have slice : ∀ h : ℝ, h ∈ Ioo yl (yl + m) →
      ENNReal.ofReal (W (h - yl)) ≤ volume ((fun x : ℝ => ((x, h) : ℝ × ℝ)) ⁻¹' A) := by
    intro h hh
    set v := h - yl with hv
    have sub : Ioo (x0 + max (-(v * g.s) / g.c) ((v * g.c - g.sig) / g.s))
          (x0 + min (v * g.c / g.s) ((g.sig - v * g.s) / g.c))
        ⊆ (fun x : ℝ => ((x, h) : ℝ × ℝ)) ⁻¹' A := by
      intro x hx
      refine ⟨?_, ?_⟩
      swap
      · show h < 3 / 2
        have : h < yl + m := hh.2
        have : m ≤ Z := min_le_left _ _
        linarith
      refine (mem_iff (a := g.sig) u z (x, h) (x - x0) v (by rw [← hx0]; ring)
        (by rw [hv, ← hyl]; ring)).2 ?_
      have a1 : -(v * g.s) / g.c < x - x0 :=
        lt_of_le_of_lt (le_max_left _ _) (by linarith [hx.1])
      have a2 : (v * g.c - g.sig) / g.s < x - x0 :=
        lt_of_le_of_lt (le_max_right _ _) (by linarith [hx.1])
      have a3 : x - x0 < v * g.c / g.s :=
        lt_of_lt_of_le (by linarith [hx.2]) (min_le_left _ _)
      have a4 : x - x0 < (g.sig - v * g.s) / g.c :=
        lt_of_lt_of_le (by linarith [hx.2]) (min_le_right _ _)
      rw [div_lt_iff₀ c0] at a1
      rw [div_lt_iff₀ s0] at a2
      rw [lt_div_iff₀ s0] at a3
      rw [lt_div_iff₀ c0] at a4
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
    refine le_trans ?_ (measure_mono sub)
    rw [Real.volume_Ioo]
    refine ENNReal.ofReal_le_ofReal ?_
    have d1 : v * g.c / g.s - -(v * g.s) / g.c = v / g.sc := by
      unfold Sq.sc; field_simp; linear_combination v * u
    have d2 : v * g.c / g.s - (v * g.c - g.sig) / g.s = g.sig / g.s := by
      field_simp; ring
    have d3 : (g.sig - v * g.s) / g.c - -(v * g.s) / g.c = g.sig / g.c := by
      field_simp; ring
    have d4 : (g.sig - v * g.s) / g.c - (v * g.c - g.sig) / g.s = (g.Ts - v) / g.sc := by
      unfold Sq.sc Sq.Ts Sq.ss Sq.scn; field_simp; linear_combination (-v) * u
    have acs : g.sig / g.c ≤ g.sig / g.s := div_le_div_of_nonneg_left sig0.le s0 G.sc_le
    have w1 : W v ≤ v / g.sc := (min_le_left _ _).trans (min_le_left _ _)
    have w2 : W v ≤ g.sig / g.c := (min_le_left _ _).trans (min_le_right _ _)
    have w3 : W v ≤ (g.Ts - v) / g.sc := min_le_right _ _
    have p : max (-(v * g.s) / g.c) ((v * g.c - g.sig) / g.s)
        ≤ min (v * g.c / g.s) ((g.sig - v * g.s) / g.c) - W v := by
      refine max_le ?_ ?_ <;> rw [le_sub_iff_add_le, le_min_iff] <;> constructor <;> linarith
    linarith
  have fub : ∫⁻ h in Ioo yl (yl + m), ENNReal.ofReal (W (h - yl)) ≤ volume A := by
    rw [Measure.volume_eq_prod, Measure.prod_apply_symm mA]
    exact (setLIntegral_mono' measurableSet_Ioo slice).trans (setLIntegral_le_lintegral _ _)
  refine le_trans (le_of_eq ?_) fub
  have nn : ∀ v ∈ Ioc 0 m, 0 ≤ W v := by
    intro v hv
    have vT : v ≤ g.Ts := hv.2.trans (min_le_right _ _)
    exact le_min (le_min (div_nonneg hv.1.le sc0.le) (div_pos sig0 c0).le)
      (div_nonneg (by linarith) sc0.le)
  have i1 : IntegrableOn (fun h => W (h - yl)) (Ioo yl (yl + m)) :=
    ((cW.comp (continuous_id.sub continuous_const)).integrableOn_Icc (a := yl) (b := yl + m)).mono_set
      Ioo_subset_Icc_self
  have n1 : 0 ≤ᵐ[volume.restrict (Ioo yl (yl + m))] fun h => W (h - yl) := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Filter.Eventually.of_forall fun h hh => ?_)
    exact nn _ ⟨by linarith [hh.1], by linarith [hh.2]⟩
  rw [← ofReal_integral_eq_lintegral_ofReal i1 n1, am, ← integral_width G m0.le (min_le_right _ _),
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith),
    intervalIntegral.integral_comp_sub_right W yl, sub_self, add_sub_cancel_left]

/-! ### One tilt -/

/-- A unit square whose tilt `(c, s)` is within `a - 1` of the tilt of `g` (measured by
`|cos Δ| + |sin Δ|`) has mass at most `1`. -/
theorem mu_le_of_vertex (G : g.Good) (V : Vertex g) (sa : g.sig * g.a = 1)
    (wide : g.a * (g.c + g.s) < 2) (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1)
    (hr : |c * g.c + s * g.s| + |s * g.c - c * g.s| ≤ g.a) :
    mu (openSq 1 z c s) ≤ 1 := by
  have s0 := G.s0
  have c0 := G.c0
  have u := G.unit
  have a0 := G.a0
  have sig0 := G.sig0
  set cr := c * g.c + s * g.s with hcr
  set sr := s * g.c - c * g.s with hsr
  set Q := openSq 1 z c s with hQ
  have mQ : MeasurableSet Q := openSq_measurable _ _ _ _
  have combo : ∀ p q x y m : ℝ, |x| < m → |y| < m → 0 ≤ m → |p * x + q * y| ≤ (|p| + |q|) * m ∧
      (0 < |p| + |q| → |p * x + q * y| < (|p| + |q|) * m) := by
    intro p q x y m hx hy m0
    have e : |p * x + q * y| ≤ |p| * |x| + |q| * |y| := by
      rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    have h1 := mul_le_mul_of_nonneg_left hx.le (abs_nonneg p)
    have h2 := mul_le_mul_of_nonneg_left hy.le (abs_nonneg q)
    refine ⟨by linarith, fun pos => ?_⟩
    rcases lt_or_eq_of_le (abs_nonneg p) with pp | pp
    · have := mul_lt_mul_of_pos_left hx pp
      linarith
    · have qp : 0 < |q| := by linarith
      have := mul_lt_mul_of_pos_left hy qp
      linarith
  have unit_r : cr ^ 2 + sr ^ 2 = 1 := by
    rw [hcr, hsr]; linear_combination (g.c ^ 2 + g.s ^ 2) * hu + u
  have pos : 0 < |cr| + |sr| := by
    rcases eq_or_ne cr 0 with e | e
    · have : sr ≠ 0 := by
        intro f
        rw [e, f] at unit_r
        norm_num at unit_r
      exact add_pos_of_nonneg_of_pos (abs_nonneg _) (abs_pos.2 this)
    · exact add_pos_of_pos_of_nonneg (abs_pos.2 e) (abs_nonneg _)
  -- the unit square lies in the square of side `a` ...
  have out : Q ⊆ openSq g.a z g.c g.s := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    have e1 : uc z g.c g.s p = cr * uc z c s p + (-sr) * vc z c s p := by
      unfold uc vc; rw [hcr, hsr]
      linear_combination (-((p.1 - z.1) * g.c + (p.2 - z.2) * g.s)) * hu
    have e2 : vc z g.c g.s p = sr * uc z c s p + cr * vc z c s p := by
      unfold uc vc; rw [hcr, hsr]
      linear_combination (-(-(p.1 - z.1) * g.s + (p.2 - z.2) * g.c)) * hu
    have le : (|cr| + |sr|) * (1 / 2) ≤ g.a / 2 := by linarith
    have le' : (|sr| + |cr|) * (1 / 2) ≤ g.a / 2 := by linarith
    refine ⟨?_, ?_⟩
    · rw [e1]
      have := (combo cr (-sr) _ _ _ h1 h2 (by norm_num)).2 (by rwa [abs_neg])
      rw [abs_neg] at this
      linarith
    · rw [e2]
      have := (combo sr cr _ _ _ h1 h2 (by norm_num)).2 (by linarith)
      linarith
  -- ... and contains the square of side `sig`
  have inn : openSq g.sig z g.c g.s ⊆ Q := by
    intro p hp
    obtain ⟨h1, h2⟩ := hp
    have e1 : uc z c s p = cr * uc z g.c g.s p + sr * vc z g.c g.s p := by
      unfold uc vc; rw [hcr, hsr]
      linear_combination (-((p.1 - z.1) * c + (p.2 - z.2) * s)) * u
    have e2 : vc z c s p = (-sr) * uc z g.c g.s p + cr * vc z g.c g.s p := by
      unfold uc vc; rw [hcr, hsr]
      linear_combination (-(-(p.1 - z.1) * s + (p.2 - z.2) * c)) * u
    have le : (|cr| + |sr|) * (g.sig / 2) ≤ 1 / 2 := by
      have := mul_le_mul_of_nonneg_right hr (show 0 ≤ g.sig / 2 by positivity)
      have e : g.a * (g.sig / 2) = 1 / 2 := by linear_combination (1 / 2 : ℝ) * sa
      linarith
    refine ⟨?_, ?_⟩
    · rw [e1]
      have := (combo cr sr _ _ _ h1 h2 (by positivity)).2 pos
      linarith
    · rw [e2]
      have := (combo (-sr) cr _ _ _ h1 h2 (by positivity)).2 (by rwa [abs_neg, add_comm])
      rw [abs_neg, add_comm |sr|] at this
      linarith
  set y := z.2 - g.a * (g.c + g.s) / 2 with hy
  set x0 := z.1 - g.a * (g.c - g.s) / 2 with hx0
  set X := ⌈x0 - g.s * g.a⌉ with hX
  set t := (X : ℝ) - x0 with ht
  have t1 : -(g.s * g.a) ≤ t := by
    have := Int.le_ceil (x0 - g.s * g.a)
    rw [← hX] at this
    linarith
  have t2 : t ≤ 1 - g.s * g.a := by
    have := Int.ceil_lt_add_one (x0 - g.s * g.a)
    rw [← hX] at this
    linarith
  have N := nu_le G z t y X (by rw [ht]) hy t1 t2 wide
  have Ar := area_le G z y hy
  have vQ : volume Q = 1 := volume_openSq z hu
  set L := g.lines (decide (t ≤ g.c * g.a - 1)) t y with hL
  set B := g.area (3 / 2 - g.off - y) with hB
  have LB : L ≤ 10000 * B := V t t1 t2 y
  have B0 : 0 ≤ B := G.area_nonneg _
  have split : volume (Q ∩ {p : ℝ × ℝ | p.2 < 3 / 2}) + volume (Q ∩ {p | (3 / 2 : ℝ) ≤ p.2}) = 1 := by
    rw [← vQ, ← measure_inter_add_sdiff Q
      (show MeasurableSet {p : ℝ × ℝ | p.2 < 3 / 2} from
        measurableSet_lt measurable_snd measurable_const)]
    congr 2
    ext p
    simp only [mem_inter_iff, mem_ofPred_eq, mem_sdiff, not_lt]
  have low : ENNReal.ofReal B ≤ volume (Q ∩ {p : ℝ × ℝ | p.2 < 3 / 2}) :=
    Ar.trans (measure_mono (inter_subset_inter_left _ inn))
  have nuQ : nu Q ≤ ENNReal.ofReal B :=
    (measure_mono out).trans (N.trans (ENNReal.ofReal_le_ofReal (by linarith)))
  rw [mu, _root_.add_apply, Measure.restrict_apply mQ, ← split]
  exact add_le_add (nuQ.trans low) le_rfl

end SquareCover.Layer.Side
