/-
  Section 3 of the paper (tilt `0 < θ ≤ 0.06`): Lemmas 4, 5 and Proposition 1, and (S), (C')
  stated in terms of the explicit chord and area formulas (equations (1), (2)).
  The geometric fact that these formulas are the chords and areas of the rotated square is
  NOT part of this file.
-/
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

namespace SquareCover.Small

/-- The hypotheses of Section 3 on `c = cos θ`, `s = sin θ`. -/
structure Tilt (c s : ℝ) : Prop where
  unit : c ^ 2 + s ^ 2 = 1
  s_pos : 0 < s
  s_le : s ≤ 6/100
  c_ge : 998/1000 ≤ c

noncomputable def m (c s : ℝ) := s / c
noncomputable def q (c s : ℝ) := (1 - c) / s
noncomputable def r (c s : ℝ) := (1 - s) * m c s - q c s

structure Facts (c s : ℝ) : Prop where
  c_le : c ≤ 1
  c_pos : 0 < c
  m_ge : s ≤ m c s
  m_le : m c s ≤ 602/10000
  m_c : m c s * c = s
  q_s : q c s * s = 1 - c
  q_nn : 0 ≤ q c s
  q_le : q c s ≤ 501/1000 * s
  m_q : 2 * q c s ≤ m c s
  r_ge : 44/100 * s ≤ r c s

theorem facts {c s : ℝ} (h : Tilt c s) : Facts c s := by
  obtain ⟨hu, hs, hs6, hc⟩ := h
  have hc1 : c ≤ 1 := by nlinarith
  have hc0 : 0 < c := by linarith
  have hmc : m c s * c = s := by unfold m; field_simp
  have hqs : q c s * s = 1 - c := by unfold q; field_simp
  have hq0 : 0 ≤ q c s := div_nonneg (by linarith) hs.le
  have hq1 : q c s * (1 + c) = s := by
    have : q c s * (1 + c) * s = s * s := by
      have e : q c s * (1 + c) * s = (q c s * s) * (1 + c) := by ring
      rw [e, hqs]; nlinarith
    exact mul_right_cancel₀ hs.ne' this
  have hqle : q c s ≤ 501/1000 * s := by nlinarith
  have hm0 : 0 ≤ m c s := div_nonneg hs.le hc0.le
  have hmge : s ≤ m c s := by nlinarith
  have hmle : m c s ≤ 602/10000 := by nlinarith
  have hmq : 2 * q c s ≤ m c s := by
    have h1 : 2 * q c s * (s * c) ≤ m c s * (s * c) := by
      have e1 : 2 * q c s * (s * c) = 2 * (q c s * s) * c := by ring
      have e2 : m c s * (s * c) = (m c s * c) * s := by ring
      rw [e1, e2, hqs, hmc]; nlinarith [sq_nonneg (1 - c)]
    exact le_of_mul_le_mul_right h1 (mul_pos hs hc0)
  refine ⟨hc1, hc0, hmge, hmle, hmc, hqs, hq0, hqle, hmq, ?_⟩
  unfold r
  nlinarith

/-! ### The densities, as cumulative functions -/

/-- Length of `[0, x]` inside a quarter: `x` clamped to `[0, 1/4]`. -/
noncomputable def cl (x : ℝ) : ℝ := max 0 (min x (1/4))

/-- `∫₀ˣ λ`. -/
noncomputable def Lam (x : ℝ) : ℝ := 53/100 * cl x + 45/100 * cl (x - 1/4) + 28/100 * cl (x - 1/2)

/-- `∫₀ˣ λᶜ`. -/
noncomputable def LamC (x : ℝ) : ℝ := Lam x - 12/100 * cl x

theorem cl_mono : Monotone cl := fun _ _ h => max_le_max le_rfl (min_le_min h le_rfl)
theorem cl_nn (x : ℝ) : 0 ≤ cl x := le_max_left _ _
theorem cl_le (x : ℝ) : cl x ≤ 1/4 := max_le (by norm_num) (min_le_right _ _)

theorem Lam_mono : Monotone Lam := by
  intro x y h
  unfold Lam
  have h1 := cl_mono h
  have h2 := cl_mono (show x - 1/4 ≤ y - 1/4 by linarith)
  have h3 := cl_mono (show x - 1/2 ≤ y - 1/2 by linarith)
  linarith

theorem Lam_le (x : ℝ) : Lam x ≤ 315/1000 := by
  unfold Lam
  linarith [cl_le x, cl_le (x - 1/4), cl_le (x - 1/2)]

theorem Lam_nn (x : ℝ) : 0 ≤ Lam x := by
  unfold Lam
  linarith [cl_nn x, cl_nn (x - 1/4), cl_nn (x - 1/2)]

/-- Piecewise description of `cl`. -/
theorem cl_cases (x : ℝ) :
    (x ≤ 0 ∧ cl x = 0) ∨ (0 ≤ x ∧ x ≤ 1/4 ∧ cl x = x) ∨ (1/4 ≤ x ∧ cl x = 1/4) := by
  unfold cl
  rcases le_total x 0 with h | h
  · exact Or.inl ⟨h, max_eq_left (le_trans (min_le_left _ _) h)⟩
  rcases le_total x (1/4) with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', by rw [min_eq_left h', max_eq_right h]⟩)
  · exact Or.inr (Or.inr ⟨h', by rw [min_eq_right h']; norm_num⟩)

/-- Below `1/4` the density is `.53`. -/
theorem Lam_low (x : ℝ) (h : x ≤ 1/4) : Lam x = 53/100 * max x 0 := by
  have h1 : cl (x - 1/4) = 0 := by
    rcases cl_cases (x - 1/4) with ⟨_, e⟩ | ⟨a, _, e⟩ | ⟨a, _⟩ <;> linarith
  have h2 : cl (x - 1/2) = 0 := by
    rcases cl_cases (x - 1/2) with ⟨_, e⟩ | ⟨a, _, e⟩ | ⟨a, _⟩ <;> linarith
  have h3 : cl x = max x 0 := by
    unfold cl; rw [min_eq_left h, max_comm]
  unfold Lam; rw [h1, h2, h3]; ring

/-- `x` clamped to `[0, K]`. -/
noncomputable def clamp (K x : ℝ) : ℝ := max 0 (min x K)

theorem clamp_cases {K : ℝ} (hK : 0 ≤ K) (x : ℝ) :
    (x ≤ 0 ∧ clamp K x = 0) ∨ (0 ≤ x ∧ x ≤ K ∧ clamp K x = x) ∨ (K ≤ x ∧ clamp K x = K) := by
  unfold clamp
  rcases le_total x 0 with h | h
  · exact Or.inl ⟨h, max_eq_left (le_trans (min_le_left _ _) h)⟩
  rcases le_total x K with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', by rw [min_eq_left h', max_eq_right h]⟩)
  · exact Or.inr (Or.inr ⟨h', by rw [min_eq_right h', max_eq_right hK]⟩)

theorem clamp_lip {K : ℝ} (hK : 0 ≤ K) (x d : ℝ) (hd : 0 ≤ d) : clamp K (x + d) - clamp K x ≤ d := by
  rcases clamp_cases hK x with ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ <;>
    rcases clamp_cases hK (x + d) with ⟨b, f⟩ | ⟨b, b', f⟩ | ⟨b, f⟩ <;> rw [e, f] <;> linarith

theorem clamp_concave {K : ℝ} (hK : 0 ≤ K) (x y d : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    clamp K (y + d) - clamp K y ≤ clamp K (x + d) - clamp K x := by
  rcases clamp_cases hK x with ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ <;>
    rcases clamp_cases hK y with ⟨b, f⟩ | ⟨b, b', f⟩ | ⟨b, f⟩ <;>
    rcases clamp_cases hK (x + d) with ⟨c, g⟩ | ⟨c, c', g⟩ | ⟨c, g⟩ <;>
    rcases clamp_cases hK (y + d) with ⟨d', i⟩ | ⟨d', d'', i⟩ | ⟨d', i⟩ <;>
    rw [e, f, g, i] <;> linarith

theorem cl_shift {K : ℝ} (hK : 0 ≤ K) (x : ℝ) : cl (x - K) = clamp (K + 1/4) x - clamp K x := by
  have hK' : (0:ℝ) ≤ K + 1/4 := by linarith
  rcases cl_cases (x - K) with ⟨a, e⟩ | ⟨a, a', e⟩ | ⟨a, e⟩ <;>
    rcases clamp_cases hK x with ⟨b, f⟩ | ⟨b, b', f⟩ | ⟨b, f⟩ <;>
    rcases clamp_cases hK' x with ⟨c, g⟩ | ⟨c, c', g⟩ | ⟨c, g⟩ <;>
    rw [e, f, g] <;> linarith

theorem Lam_clamp (x : ℝ) :
    Lam x = 8/100 * clamp (1/4) x + 17/100 * clamp (1/2) x + 28/100 * clamp (3/4) x := by
  have a : cl x = clamp (1/4) x := rfl
  have b := cl_shift (show (0:ℝ) ≤ 1/4 by norm_num) x
  have c := cl_shift (show (0:ℝ) ≤ 1/2 by norm_num) x
  rw [show (1:ℝ)/4 + 1/4 = 1/2 by norm_num] at b
  rw [show (1:ℝ)/2 + 1/4 = 3/4 by norm_num] at c
  unfold Lam
  rw [a, b, c]
  ring

/-- `λ ≤ .53`: increments are at most `.53` times the length. -/
theorem Lam_lip (x d : ℝ) (hd : 0 ≤ d) : Lam (x + d) - Lam x ≤ 53/100 * d := by
  have a := clamp_lip (show (0:ℝ) ≤ 1/4 by norm_num) x d hd
  have b := clamp_lip (show (0:ℝ) ≤ 1/2 by norm_num) x d hd
  have c := clamp_lip (show (0:ℝ) ≤ 3/4 by norm_num) x d hd
  rw [Lam_clamp, Lam_clamp]
  linarith

/-- `λ` is nonincreasing on `[0, ∞)`. -/
theorem Lam_concave (x y d : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) (hd : 0 ≤ d) :
    Lam (y + d) - Lam y ≤ Lam (x + d) - Lam x := by
  have a := clamp_concave (show (0:ℝ) ≤ 1/4 by norm_num) x y d hx hxy hd
  have b := clamp_concave (show (0:ℝ) ≤ 1/2 by norm_num) x y d hx hxy hd
  have c := clamp_concave (show (0:ℝ) ≤ 3/4 by norm_num) x y d hx hxy hd
  rw [Lam_clamp, Lam_clamp, Lam_clamp, Lam_clamp]
  linarith

/-! ### Chords: equation (1) -/

noncomputable def lo (c s u : ℝ) : ℝ := max (c - u * c / s) ((u - s) * m c s)
noncomputable def hi (c s u : ℝ) : ℝ := min (c + u * m c s) (c + s - (u - c) * c / s)

/-- Mass, for the cumulative density `D`, on the chord at offset `u` of the square whose lowest
vertex has height `b`. -/
noncomputable def CM (D : ℝ → ℝ) (c s b u : ℝ) : ℝ := max 0 (D (b + hi c s u) - D (b + lo c s u))

theorem CM_nn (D : ℝ → ℝ) (c s b u : ℝ) : 0 ≤ CM D c s b u := le_max_left _ _

theorem lo_nn {c s : ℝ} (h : Tilt c s) (u : ℝ) : 0 ≤ lo c s u := by
  have f := facts h
  unfold lo
  rcases le_total u s with hu | hu
  · refine le_trans ?_ (le_max_left _ _)
    have : u * c / s ≤ c := by
      rw [div_le_iff₀ h.s_pos]; nlinarith [f.c_pos]
    linarith
  · exact le_trans (mul_nonneg (by linarith) (le_trans h.s_pos.le f.m_ge)) (le_max_right _ _)

/-- Outside `(0, c + s)` the chord is empty. -/
theorem chord_empty {c s u : ℝ} (h : Tilt c s) (hu : u ≤ 0 ∨ c + s ≤ u) : hi c s u ≤ lo c s u := by
  have f := facts h
  have hs := h.s_pos
  have hm : 0 ≤ m c s := le_trans hs.le f.m_ge
  unfold hi lo
  rcases hu with hu | hu
  · refine le_trans (min_le_left _ _) (le_trans ?_ (le_max_left _ _))
    have h1 : u * c / s ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by nlinarith [f.c_pos]) hs.le
    have h2 : u * m c s ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hu hm
    linarith
  · refine le_trans (min_le_right _ _) (le_trans ?_ (le_max_right _ _))
    have h1 : c ≤ (u - c) * c / s := by
      rw [le_div_iff₀ hs]; nlinarith [f.c_pos]
    have h2 : c * m c s = s := by rw [mul_comm]; exact f.m_c
    have h3 : c * m c s ≤ (u - s) * m c s := mul_le_mul_of_nonneg_right (by linarith) hm
    linarith

theorem CM_zero {D : ℝ → ℝ} (hD : Monotone D) {c s b u : ℝ} (h : Tilt c s)
    (hu : u ≤ 0 ∨ c + s ≤ u) : CM D c s b u = 0 := by
  have := hD (show b + hi c s u ≤ b + lo c s u by linarith [chord_empty h hu])
  unfold CM
  exact max_eq_left (by linarith)

/-- **Lemma 4 (iv)**: one line carries at most `Λ(b, ∞)`. -/
theorem single {c s : ℝ} (h : Tilt c s) (b u : ℝ) : CM Lam c s b u ≤ 315/1000 - Lam b := by
  have h1 := Lam_le b
  refine max_le (by linarith) ?_
  have h2 := Lam_le (b + hi c s u)
  have h3 := Lam_mono (show b ≤ b + lo c s u by linarith [lo_nn h u])
  linarith

/-- The two chords when two lines meet the square, at offsets `u` and `u + 1`. -/
theorem two_chords {c s u : ℝ} (h : Tilt c s) (hu0 : 0 < u) (hu1 : u < c + s - 1) :
    ∃ l1 h1 l2 : ℝ, lo c s u = l1 ∧ hi c s u = h1 ∧ lo c s (u + 1) = l2 ∧
      hi c s (u + 1) = l1 + q c s ∧ 0 ≤ l1 ∧ l1 < h1 ∧ r c s + q c s ≤ l2 ∧ l2 < l1 + q c s ∧
      l2 ≤ m c s ∧ l2 < h1 := by
  have f := facts h
  have hs := h.s_pos
  have hs6 := h.s_le
  have hc := h.c_ge
  have hcu := f.c_le
  have hm0 : 0 ≤ m c s := le_trans hs.le f.m_ge
  have hus : u < s := by linarith
  have ha : u * c / s < c := by rw [div_lt_iff₀ hs]; nlinarith [f.c_pos]
  have hb : u * c / s * s = u * c := by field_simp
  have hnn : 0 ≤ c - u * c / s := by linarith
  -- first chord
  have e1 : lo c s u = c - u * c / s := by
    unfold lo
    exact max_eq_left (le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hm0) hnn)
  have e2 : hi c s u = c + u * m c s := by
    unfold hi
    refine min_eq_left ?_
    have h1 : (u - c) * c / s ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg (by nlinarith [f.c_pos]) hs.le
    have h2 : u * m c s ≤ s := by
      have := mul_le_mul hus.le (show m c s ≤ 1 by linarith [f.m_le]) hm0 hs.le
      linarith
    linarith
  -- second chord
  have hneg : c - (u + 1) * c / s ≤ 0 := by
    have : c ≤ (u + 1) * c / s := by rw [le_div_iff₀ hs]; nlinarith [f.c_pos]
    linarith
  have hpos : 0 ≤ (u + 1 - s) * m c s := mul_nonneg (by linarith) hm0
  have e3 : lo c s (u + 1) = (u + 1 - s) * m c s := by
    unfold lo; exact max_eq_right (le_trans hneg hpos)
  have e4' : c + s - (u + 1 - c) * c / s = c - u * c / s + q c s := by
    unfold q
    have hu' := h.unit
    field_simp
    linear_combination hu'
  have hlt : (u + 1 - s) * m c s ≤ m c s := by
    have := mul_le_mul_of_nonneg_right (show u + 1 - s ≤ 1 by linarith) hm0
    linarith
  have hge : r c s + q c s ≤ (u + 1 - s) * m c s := by
    have := mul_le_mul_of_nonneg_right (show 1 - s ≤ u + 1 - s by linarith) hm0
    unfold r; linarith
  have hmu : m c s ≤ c + u * m c s := by
    have := mul_nonneg hu0.le hm0
    linarith [f.m_le]
  have hmh1 : (u + 1 - s) * m c s < c + u * m c s := by linarith [f.m_le, hlt, mul_nonneg hu0.le hm0]
  -- l2 < h2
  have h22 : (u + 1 - s) * m c s < c - u * c / s + q c s := by
    have key : ((u + 1 - s) * m c s) * (s * c) < (c - u * c / s + q c s) * (s * c) := by
      have eL : ((u + 1 - s) * m c s) * (s * c) = (u + 1 - s) * (m c s * c) * s := by ring
      have eR : (c - u * c / s + q c s) * (s * c)
          = (c * s - (u * c / s * s) + q c s * s) * c := by ring
      rw [eL, eR, f.m_c, hb, f.q_s]
      have hu' := h.unit
      have hfac : (c * s - u * c + (1 - c)) * c - (u + 1 - s) * s * s = (c + s - 1) - u := by
        linear_combination (s - u - 1) * hu'
      nlinarith
    exact lt_of_mul_lt_mul_right key (mul_pos hs f.c_pos).le
  have e2' : hi c s (u + 1) = c - u * c / s + q c s := by
    unfold hi
    rw [e4']
    refine min_eq_right ?_
    have h1 : 0 ≤ u * c / s := div_nonneg (mul_nonneg hu0.le f.c_pos.le) hs.le
    have h2 : q c s ≤ (u + 1) * m c s := by
      have := mul_nonneg hu0.le hm0
      linarith [f.m_q, f.q_nn]
    linarith
  refine ⟨_, _, _, e1, e2, e3, e2', hnn, ?_, hge, h22, hlt, hmh1⟩
  have h1 : 0 ≤ u * m c s := mul_nonneg hu0.le hm0
  have h2 : 0 ≤ u * c / s := div_nonneg (mul_nonneg hu0.le f.c_pos.le) hs.le
  rcases eq_or_lt_of_le h1 with h3 | h3
  · have : 0 < u * m c s := mul_pos hu0 (lt_of_lt_of_le hs f.m_ge)
    linarith
  · linarith

/-- The mass of both chords, written out. -/
theorem two_sum {c s u : ℝ} (h : Tilt c s) (hu0 : 0 < u) (hu1 : u < c + s - 1) (b : ℝ) :
    ∃ l1 h1 l2 : ℝ, 0 ≤ l1 ∧ l1 < h1 ∧ r c s + q c s ≤ l2 ∧ l2 < l1 + q c s ∧ l2 ≤ m c s ∧
      l2 < h1 ∧ CM Lam c s b u + CM Lam c s b (u + 1)
        = (Lam (b + h1) - Lam (b + l1)) + (Lam (b + (l1 + q c s)) - Lam (b + l2)) := by
  obtain ⟨l1, h1, l2, e1, e2, e3, e4, a1, a2, a3, a4, a5, a6⟩ := two_chords h hu0 hu1
  refine ⟨l1, h1, l2, a1, a2, a3, a4, a5, a6, ?_⟩
  have m1 := Lam_mono (show b + l1 ≤ b + h1 by linarith)
  have m2 := Lam_mono (show b + l2 ≤ b + (l1 + q c s) by linarith)
  unfold CM
  rw [e1, e2, e3, e4, max_eq_right (by linarith), max_eq_right (by linarith)]

/-- **Lemma 4 (i)**, two lines. -/
theorem two_nonneg {c s u b : ℝ} (h : Tilt c s) (hu0 : 0 < u) (hu1 : u < c + s - 1) (hb : 0 ≤ b) :
    CM Lam c s b u + CM Lam c s b (u + 1) ≤ 315/1000 - Lam b := by
  have f := facts h
  obtain ⟨l1, h1, l2, a1, a2, a3, a4, a5, a6, e⟩ := two_sum h hu0 hu1 b
  have hr : 0 ≤ r c s := le_trans (by linarith [h.s_pos]) f.r_ge
  have hq := f.q_nn
  rw [e]
  rcases le_or_gt l2 l1 with hc | hc
  · have k1 := Lam_le (b + h1)
    have k2 := Lam_concave b (b + l1) (q c s) hb (by linarith) hq
    have k3 := Lam_mono (show b + q c s ≤ b + l2 by linarith)
    have e' : b + l1 + q c s = b + (l1 + q c s) := by ring
    rw [e'] at k2
    linarith
  · have k0 : Lam (b + h1) + Lam (b + (l1 + q c s)) ≤ 315/1000 + Lam (b + (l1 + q c s)) := by
      linarith [Lam_le (b + h1)]
    have k2 := Lam_concave b (b + l2) (l1 + q c s - l2) hb (by linarith) (by linarith)
    have e' : b + l2 + (l1 + q c s - l2) = b + (l1 + q c s) := by ring
    rw [e'] at k2
    have k3 := Lam_mono (show b + (l1 + q c s - l2) ≤ b + l1 by linarith)
    linarith

/-- **Lemma 4 (iii)**. -/
theorem two_neg {c s u t : ℝ} (h : Tilt c s) (hu0 : 0 < u) (hu1 : u < c + s - 1) (ht : 0 ≤ t) :
    CM Lam c s (-t) u + CM Lam c s (-t) (u + 1) ≤ 315/1000 + 53/100 * min (q c s) (t - r c s) := by
  have f := facts h
  obtain ⟨l1, h1, l2, a1, a2, a3, a4, a5, a6, e⟩ := two_sum h hu0 hu1 (-t)
  have hr : 0 ≤ r c s := le_trans (by linarith [h.s_pos]) f.r_ge
  have hq := f.q_nn
  have hmle := f.m_le
  have hqle : q c s ≤ 301/10000 := by linarith [f.q_le, h.s_le]
  rw [e]
  rw [mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 53/100), ← min_add_add_left]
  rcases le_or_gt l2 l1 with hc | hc
  · have k1 := Lam_le (-t + h1)
    have k2 := Lam_lip (-t + l1) (q c s) hq
    have e' : -t + l1 + q c s = -t + (l1 + q c s) := by ring
    rw [e'] at k2
    have k3 := Lam_mono (show r c s + q c s - t ≤ -t + l2 by linarith)
    rw [Lam_low (r c s + q c s - t) (by linarith)] at k3
    have k4 := le_max_left (r c s + q c s - t) 0
    have k5 := le_max_right (r c s + q c s - t) 0
    refine le_min ?_ ?_ <;> linarith
  · have k0 := Lam_le (-t + h1)
    rw [Lam_low (-t + l1) (by linarith), Lam_low (-t + (l1 + q c s)) (by linarith),
      Lam_low (-t + l2) (by linarith)]
    refine le_min ?_ ?_
    · have : max (-t + (l1 + q c s)) 0 - max (-t + l1) 0 - max (-t + l2) 0 ≤ q c s := by
        have k1 : max (-t + (l1 + q c s)) 0 ≤ max (-t + l1) 0 + q c s :=
          max_le (by linarith [le_max_left (-t + l1) 0]) (by linarith [le_max_right (-t + l1) 0])
        linarith [le_max_right (-t + l2) 0]
      linarith
    · have : max (-t + (l1 + q c s)) 0 - max (-t + l1) 0 - max (-t + l2) 0 ≤ t - r c s := by
        have k4 := le_max_left (-t + l1) 0
        have k5 := le_max_right (-t + l1) 0
        have k6 := le_max_left (-t + l2) 0
        have k7 := le_max_right (-t + l2) 0
        rcases le_total (-t + (l1 + q c s)) 0 with hz | hz
        · rw [max_eq_right hz]; linarith
        · rw [max_eq_left hz]
          rcases le_total t l1 with hl | hl
          · have k8 : -t + l1 ≤ max (-t + l1) 0 := k4
            linarith
          · linarith
      linarith

/-- At most two consecutive offsets carry mass, so a sum over any set of lines is bounded by the
one- and two-line bounds. -/
theorem sum_lines {c s : ℝ} (h : Tilt c s) (f : ℝ → ℝ) (v A : ℝ) (hA : 0 ≤ A)
    (hz : ∀ u, u ≤ 0 ∨ c + s ≤ u → f u = 0) (h1 : ∀ u, f u ≤ A)
    (h2 : ∀ u, 0 < u → u < c + s - 1 → f u + f (u + 1) ≤ A) (J : Finset ℤ) :
    ∑ j ∈ J, f (v + j) ≤ A := by
  classical
  have f' := facts h
  have hcs : c + s < 2 := by linarith [f'.c_le, h.s_le]
  set j0 : ℤ := ⌊-v⌋ + 1 with hj0
  have e1 : -v < (j0 : ℝ) := by rw [hj0]; push_cast; exact Int.lt_floor_add_one _
  have e2 : (j0 : ℝ) ≤ -v + 1 := by
    rw [hj0]; push_cast; linarith [Int.floor_le (-v)]
  have hsupp : ∀ j : ℤ, f (v + j) ≠ 0 → j = j0 ∨ j = j0 + 1 := by
    intro j hj
    have a : 0 < v + j := by
      by_contra hh; exact hj (hz _ (Or.inl (le_of_not_gt hh)))
    have b : v + j < c + s := by
      by_contra hh; exact hj (hz _ (Or.inr (le_of_not_gt hh)))
    have c1 : j0 - 1 < j := by
      have : ((j0 - 1 : ℤ) : ℝ) < j := by push_cast; linarith
      exact_mod_cast this
    have c2 : j < j0 + 2 := by
      have : (j : ℝ) < ((j0 + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    omega
  have hle : ∑ j ∈ J, f (v + j) ≤ ∑ j ∈ ({j0, j0 + 1} : Finset ℤ), max 0 (f (v + j)) := by
    calc ∑ j ∈ J, f (v + j) = ∑ j ∈ J.filter (fun j : ℤ => f (v + j) ≠ 0), f (v + j) :=
          (Finset.sum_filter_ne_zero J).symm
      _ ≤ ∑ j ∈ J.filter (fun j : ℤ => f (v + j) ≠ 0), max 0 (f (v + j)) :=
          Finset.sum_le_sum fun j _ => le_max_right _ _
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun j _ _ => le_max_left _ _
          rcases hsupp j (Finset.mem_filter.1 hj).2 with rfl | rfl <;> simp
  refine le_trans hle ?_
  rw [Finset.sum_pair (by omega)]
  have e3 : v + ((j0 + 1 : ℤ) : ℝ) = (v + j0) + 1 := by push_cast; ring
  rw [e3]
  set u := v + (j0 : ℝ) with hu
  have hu0 : 0 < u := by linarith
  rcases lt_or_ge u (c + s - 1) with hlt | hge
  · have a1 := h1 u
    have a2 := h1 (u + 1)
    have a3 := h2 u hu0 hlt
    rcases le_total (f u) 0 with p | p <;> rcases le_total (f (u + 1)) 0 with p' | p' <;>
      simp only [max_eq_left, max_eq_right, p, p'] <;> linarith
  · rw [hz (u + 1) (Or.inr (by linarith)), max_self, add_zero]
    exact max_le hA (h1 u)

/-- **Lemma 4 (i)**: all lines, `b ≥ 0`. -/
theorem T_nonneg {c s b : ℝ} (h : Tilt c s) (hb : 0 ≤ b) (v : ℝ) (J : Finset ℤ) :
    ∑ j ∈ J, CM Lam c s b (v + j) ≤ 315/1000 - Lam b :=
  sum_lines h (CM Lam c s b) v _ (by linarith [Lam_le b])
    (fun _ hu => CM_zero Lam_mono h hu) (single h b) (fun _ a1 a2 => two_nonneg h a1 a2 hb) J

/-- **Lemma 4 (ii)**: all lines, `b = -t ≤ 0`. -/
theorem T_neg {c s t : ℝ} (h : Tilt c s) (ht : 0 ≤ t) (v : ℝ) (J : Finset ℤ) :
    ∑ j ∈ J, CM Lam c s (-t) (v + j)
      ≤ 315/1000 + 53/100 * min (q c s) (max (t - r c s) 0) := by
  have f := facts h
  have hm : 0 ≤ min (q c s) (max (t - r c s) 0) := le_min f.q_nn (le_max_right _ _)
  have h0 : Lam (-t) = 0 := by
    rw [Lam_low (-t) (by linarith), max_eq_right (by linarith), mul_zero]
  refine sum_lines h (CM Lam c s (-t)) v _ (by linarith)
    (fun _ hu => CM_zero Lam_mono h hu) (fun u => ?_) (fun u a1 a2 => ?_) J
  · have := single h (-t) u
    rw [h0] at this
    linarith
  · have := two_neg h a1 a2 ht
    have k : min (q c s) (t - r c s) ≤ min (q c s) (max (t - r c s) 0) :=
      min_le_min le_rfl (le_max_left _ _)
    linarith

/-! ### Areas: the trapezoid function and equation (2) -/

/-- Area of the square below height `z` above its lowest vertex. -/
noncomputable def N (c s z : ℝ) : ℝ :=
  if z ≤ 0 then 0 else if z ≤ s then z ^ 2 / (2 * s * c) else if z ≤ c then (z - s/2) / c
  else if z ≤ c + s then 1 - (c + s - z) ^ 2 / (2 * s * c) else 1

noncomputable def Ab (c s b : ℝ) : ℝ := N c s (-b)
noncomputable def Eb (c s b : ℝ) : ℝ :=
  26/100 * N c s (1 - b) + 24/100 * N c s (3/4 - b) - 1/2 * N c s (1/4 - b)

/-- `χ`, the derivative of `N`. -/
noncomputable def chi (c s z : ℝ) : ℝ := max 0 (min (min (z / (s * c)) (1 / c)) ((c + s - z) / (s * c)))

theorem N_low {c s z : ℝ} (h0 : 0 ≤ z) (h1 : z ≤ s) : N c s z = z ^ 2 / (2 * s * c) := by
  unfold N
  by_cases hz : z ≤ 0
  · have : z = 0 := le_antisymm hz h0
    simp [this]
  · rw [if_neg hz, if_pos h1]

theorem N_mid {c s z : ℝ} (h : Tilt c s) (h0 : s ≤ z) (h1 : z ≤ c) : N c s z = (z - s/2) / c := by
  have hs := h.s_pos
  have hc := (facts h).c_pos
  unfold N
  rw [if_neg (by linarith)]
  by_cases hz : z ≤ s
  · have : z = s := le_antisymm hz h0
    rw [if_pos hz, this]; field_simp; ring
  · rw [if_neg hz, if_pos h1]

theorem N_top {c s z : ℝ} (h : Tilt c s) (h0 : c ≤ z) :
    N c s z = 1 - (max (c + s - z) 0) ^ 2 / (2 * s * c) := by
  have hs := h.s_pos
  have hc := (facts h).c_pos
  have hsc : s < c := by linarith [h.s_le, h.c_ge]
  unfold N
  rw [if_neg (by linarith), if_neg (by linarith)]
  by_cases h1 : z ≤ c
  · have : z = c := le_antisymm h1 h0
    rw [if_pos h1, this, max_eq_left (by linarith)]
    field_simp; ring
  · rw [if_neg h1]
    by_cases h2 : z ≤ c + s
    · rw [if_pos h2, max_eq_left (by linarith)]
    · rw [if_neg h2, max_eq_right (by linarith)]; simp

/-- `N` is nondecreasing with slope at most `1/c`. -/
theorem N_step {c s x y : ℝ} (h : Tilt c s) (hxy : x ≤ y) :
    N c s x ≤ N c s y ∧ N c s y - N c s x ≤ (y - x) / c := by
  have hs := h.s_pos
  have f := facts h
  have hc := f.c_pos
  have hsc : s < c := by linarith [h.s_le, h.c_ge]
  -- four clamped pieces
  let p : ℝ → ℝ := fun z => (max 0 (min z s)) ^ 2 / (2 * s * c)
  let pm : ℝ → ℝ := fun z => (max s (min z c) - s) / c
  let pt : ℝ → ℝ := fun z => s / (2 * c) - (s - max 0 (min (z - c) s)) ^ 2 / (2 * s * c)
  have rep : ∀ z, N c s z = p z + pm z + pt z := by
    intro z
    simp only [p, pm, pt]
    rcases le_total z 0 with a | a
    · rw [show N c s z = 0 from if_pos a, min_eq_left (show z ≤ s by linarith), max_eq_left a,
        min_eq_left (show z ≤ c by linarith), max_eq_left (show z ≤ s by linarith),
        min_eq_left (show z - c ≤ s by linarith), max_eq_left (show z - c ≤ 0 by linarith)]
      field_simp; ring
    rcases le_total z s with b | b
    · rw [N_low a b, min_eq_left b, max_eq_right a, min_eq_left (show z ≤ c by linarith),
        max_eq_left b, min_eq_left (show z - c ≤ s by linarith),
        max_eq_left (show z - c ≤ 0 by linarith)]
      field_simp; ring
    rcases le_total z c with d | d
    · rw [N_mid h b d, min_eq_right b, max_eq_right hs.le, min_eq_left d, max_eq_right b,
        min_eq_left (show z - c ≤ s by linarith), max_eq_left (show z - c ≤ 0 by linarith)]
      field_simp; ring
    rw [N_top h d, min_eq_right b, max_eq_right hs.le, min_eq_right d, max_eq_right hsc.le]
    rcases le_total (z - c) s with e | e
    · rw [min_eq_left e, max_eq_right (show 0 ≤ z - c by linarith),
        max_eq_left (show 0 ≤ c + s - z by linarith)]
      field_simp; ring
    · rw [min_eq_right e, max_eq_right hs.le, max_eq_right (show c + s - z ≤ 0 by linarith)]
      field_simp; ring
  have cm : ∀ (a b u v : ℝ), a ≤ b → u ≤ v →
      0 ≤ max a (min v b) - max a (min u b) ∧ True := by
    intro a b u v _ huv
    exact ⟨sub_nonneg.2 (max_le_max le_rfl (min_le_min huv le_rfl)), trivial⟩
  -- increments of the clamps
  set d1 := max 0 (min y s) - max 0 (min x s) with hd1
  set d2 := max s (min y c) - max s (min x c) with hd2
  set d3 := max 0 (min (y - c) s) - max 0 (min (x - c) s) with hd3
  have n1 : 0 ≤ d1 := (cm 0 s x y hs.le hxy).1
  have n2 : 0 ≤ d2 := (cm s c x y hsc.le hxy).1
  have n3 : 0 ≤ d3 := (cm 0 s (x - c) (y - c) hs.le (by linarith)).1
  have tot : d1 + d2 + d3 ≤ y - x := by
    have g : ∀ z, max 0 (min z s) + max s (min z c) + max 0 (min (z - c) s)
        = clamp (c + s) z + s := by
      intro z
      have hcs : 0 ≤ c + s := by linarith
      rcases le_total z s with a | a
      · rw [min_eq_left a, min_eq_left (show z ≤ c by linarith), max_eq_left a,
          min_eq_left (show z - c ≤ s by linarith), max_eq_left (show z - c ≤ 0 by linarith)]
        unfold clamp
        rw [min_eq_left (show z ≤ c + s by linarith)]
        ring
      rcases le_total z c with b | b
      · rw [min_eq_right a, max_eq_right hs.le, min_eq_left b, max_eq_right a,
          min_eq_left (show z - c ≤ s by linarith), max_eq_left (show z - c ≤ 0 by linarith)]
        unfold clamp
        rw [min_eq_left (show z ≤ c + s by linarith), max_eq_right (show 0 ≤ z by linarith)]
        ring
      rw [min_eq_right a, max_eq_right hs.le, min_eq_right b, max_eq_right hsc.le]
      unfold clamp
      rcases le_total (z - c) s with e | e
      · rw [min_eq_left e, max_eq_right (show 0 ≤ z - c by linarith),
          min_eq_left (show z ≤ c + s by linarith), max_eq_right (show 0 ≤ z by linarith)]
        ring
      · rw [min_eq_right e, max_eq_right hs.le, min_eq_right (show c + s ≤ z by linarith),
          max_eq_right hcs]
        ring
    have l := clamp_lip (show 0 ≤ c + s by linarith) x (y - x) (by linarith)
    rw [show x + (y - x) = y by ring] at l
    have gx := g x
    have gy := g y
    simp only [hd1, hd2, hd3]
    linarith
  have u1 : max 0 (min y s) ≤ s := max_le hs.le (min_le_right _ _)
  have u3 : max 0 (min (y - c) s) ≤ s := max_le hs.le (min_le_right _ _)
  have l1 : 0 ≤ max 0 (min x s) := le_max_left _ _
  have l3 : 0 ≤ max 0 (min (x - c) s) := le_max_left _ _
  have diff : N c s y - N c s x
      = (d1 * ((max 0 (min y s) + max 0 (min x s)) / (2 * s)) + d2
        + d3 * ((2 * s - max 0 (min (y - c) s) - max 0 (min (x - c) s)) / (2 * s))) / c := by
    rw [rep x, rep y]
    simp only [p, pm, pt, hd1, hd2, hd3]
    field_simp
    ring
  have w1 : 0 ≤ (max 0 (min y s) + max 0 (min x s)) / (2 * s)
      ∧ (max 0 (min y s) + max 0 (min x s)) / (2 * s) ≤ 1 := by
    refine ⟨div_nonneg (by linarith [le_max_left 0 (min y s)]) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    have : max 0 (min x s) ≤ s := max_le hs.le (min_le_right _ _)
    linarith
  have w3 : 0 ≤ (2 * s - max 0 (min (y - c) s) - max 0 (min (x - c) s)) / (2 * s)
      ∧ (2 * s - max 0 (min (y - c) s) - max 0 (min (x - c) s)) / (2 * s) ≤ 1 := by
    have : max 0 (min (x - c) s) ≤ s := max_le hs.le (min_le_right _ _)
    refine ⟨div_nonneg (by linarith) (by linarith), ?_⟩
    rw [div_le_one (by linarith)]
    linarith [le_max_left 0 (min (y - c) s)]
  have a1 := mul_nonneg n1 w1.1
  have a3 := mul_nonneg n3 w3.1
  have b1 := mul_le_of_le_one_right n1 w1.2
  have b3 := mul_le_of_le_one_right n3 w3.2
  constructor
  · have : 0 ≤ N c s y - N c s x := by
      rw [diff]; exact div_nonneg (by linarith) hc.le
    linarith
  · rw [diff]
    exact div_le_div_of_nonneg_right (by linarith) hc.le

theorem N_nn {c s : ℝ} (h : Tilt c s) (z : ℝ) : 0 ≤ N c s z := by
  have h0 : N c s (min z 0) = 0 := if_pos (min_le_right _ _)
  have := (N_step h (min_le_left z 0)).1
  linarith

theorem Eb_nn {c s : ℝ} (h : Tilt c s) (b : ℝ) : 0 ≤ Eb c s b := by
  have a := (N_step h (show 1/4 - b ≤ 1 - b by linarith)).1
  have d := (N_step h (show 1/4 - b ≤ 3/4 - b by linarith)).1
  unfold Eb; linarith

/-- **Lemma 5 (i)**. -/
theorem E_ge {c s b : ℝ} (h : Tilt c s) (hb0 : 0 ≤ b) (hb1 : b ≤ 3/4) :
    315/1000 - Lam b ≤ Eb c s b := by
  have f := facts h
  have hs := h.s_pos
  have hs6 := h.s_le
  have hc := h.c_ge
  have hc0 := f.c_pos
  have hc1 := f.c_le
  set δ := (1 - c) ^ 2 / (2 * s * c) with hδ
  have hδ0 : 0 ≤ δ := div_nonneg (sq_nonneg _) (by positivity)
  have hδq : δ = q c s * (1 - c) / (2 * c) := by rw [hδ]; unfold q; field_simp
  -- `N z ≥ (z - s/2)/c` below `c`, and `N z ≥ (z - s/2)/c - δ` up to `1`
  have lower : ∀ z, z ≤ c → (z - s/2) / c ≤ N c s z := by
    intro z hz
    rcases le_total s z with a | a
    · rw [N_mid h a hz]
    rcases le_total 0 z with a' | a'
    · rw [N_low a' a]
      have e : (z - s/2) / c = (2 * s * z - s ^ 2) / (2 * s * c) := by field_simp
      rw [e]
      exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg (z - s)]) (by positivity)
    · have : (z - s/2) / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hc0.le
      exact le_trans this (N_nn h z)
  have top : ∀ z, z ≤ 1 → (z - s/2) / c - δ ≤ N c s z := by
    intro z hz
    rcases le_total z c with a | a
    · linarith [lower z a]
    have hcs : 1 ≤ c + s := by
      have hu := h.unit
      have e : (c + s) ^ 2 = 1 + 2 * c * s := by linear_combination hu
      nlinarith [mul_pos hc0 hs]
    rw [N_top h a, max_eq_left (by linarith)]
    have e : (z - s/2) / c - (1 - (c + s - z) ^ 2 / (2 * s * c)) = (z - c) ^ 2 / (2 * s * c) := by
      field_simp; ring
    have : (z - c) ^ 2 / (2 * s * c) ≤ δ :=
      div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    linarith
  have t1 := top (1 - b) (by linarith)
  have t2 := lower (3/4 - b) (by linarith)
  unfold Eb
  rcases le_total b (1/4 - s) with a | a
  · have e2 := N_mid h (show s ≤ 1/4 - b by linarith) (show 1/4 - b ≤ c by linarith)
    have e1 := N_mid h (show s ≤ 3/4 - b by linarith) (show 3/4 - b ≤ c by linarith)
    have key : 26/100 * ((1 - b - s/2) / c - δ) + 24/100 * ((3/4 - b - s/2) / c)
        - 1/2 * ((1/4 - b - s/2) / c) = 315/1000 / c - 26/100 * δ := by
      field_simp; ring
    have big : 315/1000 ≤ 315/1000 / c - 26/100 * δ := by
      have e : 315/1000 / c - 315/1000 = 315/1000 * ((1 - c) / c) := by field_simp
      have e' : δ = q c s / 2 * ((1 - c) / c) := by rw [hδq]; field_simp
      have h1 : 0 ≤ (1 - c) / c := div_nonneg (by linarith) hc0.le
      have h2 : 26/100 * (q c s / 2) ≤ 315/1000 := by linarith [f.q_le]
      have h3 := mul_le_mul_of_nonneg_right h2 h1
      rw [e']
      linarith
    have hL := Lam_nn b
    rw [e2]
    linarith
  · have up : N c s (1/4 - b) ≤ max (1/4 - b) 0 / c := by
      rcases le_total (1/4 - b) 0 with z | z
      · rw [show N c s (1/4 - b) = 0 from if_pos z]
        exact div_nonneg (le_max_right _ _) hc0.le
      · have zs : 1/4 - b ≤ s := by linarith
        rw [N_low z zs, max_eq_left z]
        have e : (1/4 - b) / c = 2 * s * (1/4 - b) / (2 * s * c) := by field_simp
        rw [e]
        exact div_le_div_of_nonneg_right (by nlinarith) (by positivity)
    have W : 315/1000 - Lam b + 16/1000
        ≤ 26/100 * (1 - b) + 24/100 * (3/4 - b) - 1/2 * max (1/4 - b) 0 := by
      have hb19 : 19/100 ≤ b := by linarith
      rcases le_total b (1/4) with z | z
      · rw [max_eq_left (by linarith), Lam_low b z, max_eq_left hb0]; linarith
      rw [max_eq_right (by linarith)]
      rcases le_total b (1/2) with z' | z'
      · have e : Lam b = 53/100 * (1/4) + 45/100 * (b - 1/4) := by
          have c1 : cl b = 1/4 := by unfold cl; rw [min_eq_right z]; norm_num
          have c2 : cl (b - 1/4) = b - 1/4 := by
            unfold cl; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          have c3 : cl (b - 1/2) = 0 := by
            unfold cl; exact max_eq_left (le_trans (min_le_left _ _) (by linarith))
          unfold Lam; rw [c1, c2, c3] <;> ring
        rw [e]; linarith
      · have e : Lam b = 53/100 * (1/4) + 45/100 * (1/4) + 28/100 * (b - 1/2) := by
          have c1 : cl b = 1/4 := by unfold cl; rw [min_eq_right z]; norm_num
          have c2 : cl (b - 1/4) = 1/4 := by
            unfold cl; rw [min_eq_right (by linarith)]; norm_num
          have c3 : cl (b - 1/2) = b - 1/2 := by
            unfold cl; rw [min_eq_left (by linarith), max_eq_right (by linarith)]
          unfold Lam; rw [c1, c2, c3] <;> ring
        rw [e]; linarith
    set V := 26/100 * (1 - b) + 24/100 * (3/4 - b) - 1/2 * max (1/4 - b) 0 with hV
    have key : V / c - s / (4 * c) - 26/100 * δ
        = 26/100 * ((1 - b - s/2) / c - δ) + 24/100 * ((3/4 - b - s/2) / c)
          - 1/2 * (max (1/4 - b) 0 / c) := by
      rw [hV]; field_simp; ring
    have hV0 : 0 ≤ V := by linarith [Lam_le b]
    have h1 : V ≤ V / c := by rw [le_div_iff₀ hc0]; nlinarith
    have h2 : s / (4 * c) ≤ 151/10000 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    have h3 : δ ≤ 1/10000 := by
      rw [hδ, div_le_iff₀ (by positivity)]
      have : (1 - c) ≤ 2/1000 := by linarith
      have h4 : 1 - c ≤ s ^ 2 := by
        have hu := h.unit
        nlinarith
      nlinarith [mul_le_mul this h4 (by linarith) (by norm_num : (0:ℝ) ≤ 2/1000)]
    linarith

/-- **Lemma 5 (ii), (iii)** on `0 ≤ t ≤ c - 3/4`. -/
theorem low_range {c s t : ℝ} (h : Tilt c s) (ht0 : 0 ≤ t) (ht1 : t ≤ c - 3/4) :
    315/1000 + 53/100 * min (q c s) (max (t - r c s) 0) ≤ Ab c s (-t) + Eb c s (-t) ∧
    315/1000 + 24/100 * Ab c s (-t) ≤ Ab c s (-t) / 2 + Eb c s (-t) := by
  have f := facts h
  have hs := h.s_pos
  have hs6 := h.s_le
  have hc := h.c_ge
  have hc0 := f.c_pos
  have hc1 := f.c_le
  have hq := f.q_nn
  have hsc : 0 < 2 * s * c := by positivity
  set U := (max (c + s - 1 - t) 0) ^ 2 / (2 * s * c) with hU
  set B := s / (2 * c) - t / c - U with hB
  have eA : Ab c s (-t) = N c s t := by simp [Ab]
  have eE : Eb c s (-t) - 315/1000 = 55/1000 * (1 / c - 1) + 26/100 * B := by
    have h1 : N c s (1 - -t) = 1 - U := by
      rw [sub_neg_eq_add, N_top h (by linarith), hU]
      congr 3; ring
    have h2 := N_mid h (show s ≤ 3/4 - -t by linarith) (show 3/4 - -t ≤ c by linarith)
    have h3 := N_mid h (show s ≤ 1/4 - -t by linarith) (show 1/4 - -t ≤ c by linarith)
    unfold Eb
    rw [h1, h2, h3, hB]
    field_simp
    ring
  have mid : 0 ≤ 55/1000 * (1 / c - 1) := by
    have : 1 ≤ 1 / c := by rw [le_div_iff₀ hc0]; linarith
    linarith
  have hcs1 : c + s - 1 = s * (1 - q c s) := by
    have := f.q_s
    linear_combination this
  -- the two facts `A + .26 B ≥ .53 min`, `.26 (A + B) ≥ 0`
  have main : 53/100 * min (q c s) (max (t - r c s) 0) ≤ N c s t + 26/100 * B ∧
      0 ≤ 26/100 * (N c s t + B) := by
    have hqsmall : q c s ≤ 301/10000 := by linarith [f.q_le]
    rcases le_total t (c + s - 1) with a | a
    · have hts : t ≤ s := by linarith
      have eN := N_low (c := c) ht0 hts
      have eU : U = (c + s - 1 - t) ^ 2 / (2 * s * c) := by
        rw [hU, max_eq_left (by linarith)]
      have eB : B = (s ^ 2 * (2 * q c s - q c s ^ 2) - 2 * s * q c s * t - t ^ 2) / (2 * s * c) := by
        rw [hB, eU, hcs1]
        field_simp
        ring
      have hBN : 0 ≤ N c s t + B := by
        have e : N c s t + B = s * q c s * (s * (2 - q c s) - 2 * t) / (2 * s * c) := by
          rw [eN, eB]; field_simp; ring
        rw [e]
        refine div_nonneg (mul_nonneg (mul_nonneg hs.le hq) ?_) hsc.le
        have : t ≤ s * (1 - q c s) := by linarith
        nlinarith [mul_nonneg hs.le hq]
      refine ⟨?_, by linarith⟩
      have quad : 53/100 * (t - r c s) ≤ 74/100 * N c s t := by
        rw [eN]
        have e : 74/100 * (t ^ 2 / (2 * s * c)) = 74/100 * t ^ 2 / (2 * s * c) := by ring
        rw [e, le_div_iff₀ hsc]
        have hr := f.r_ge
        have h1 : 53 * (s * c) ≤ 148 * r c s := by
          have : s * c ≤ s := mul_le_of_le_one_right hs.le hc1
          linarith
        have h2 : 0 ≤ s * c * (148 * r c s - 53 * (s * c)) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith [sq_nonneg (148 * t - 106 * (s * c))]
      have nn := N_nn h (c := c) (s := s) t
      have k : 53/100 * min (q c s) (max (t - r c s) 0) ≤ 74/100 * N c s t := by
        have h1 := min_le_right (q c s) (max (t - r c s) 0)
        have h2 : max (t - r c s) 0 ≤ 100/53 * (74/100 * N c s t) :=
          max_le (by linarith) (by linarith)
        linarith
      linarith
    have hU0 : U = 0 := by
      rw [hU, max_eq_right (by linarith)]; simp
    have hmin : 53/100 * min (q c s) (max (t - r c s) 0) ≤ 53/100 * q c s := by
      have := min_le_left (q c s) (max (t - r c s) 0)
      linarith
    rcases le_total t s with a' | a'
    · have eN := N_low (c := c) ht0 a'
      have hx : s * (969/1000) ≤ t := by
        have h1 : s * (969/1000) ≤ s * (1 - q c s) := mul_le_mul_of_nonneg_left (by linarith) hs.le
        linarith
      have eB : B = (s - 2 * t) / (2 * c) := by rw [hB, hU0]; field_simp; ring
      constructor
      · refine le_trans hmin ?_
        have e : N c s t + 26/100 * B = (t ^ 2 - 52/100 * s * t + 26/100 * s ^ 2) / (2 * s * c) := by
          rw [eN, eB]; field_simp; ring
        rw [e, le_div_iff₀ hsc]
        have h1 : 69/100 * s ^ 2 ≤ t ^ 2 - 52/100 * s * t + 26/100 * s ^ 2 := by
          nlinarith [mul_nonneg (show 0 ≤ t - s * (969/1000) by linarith)
            (show 0 ≤ t + s * (969/1000) - 52/100 * s by linarith)]
        have h2 : 53/100 * q c s * (2 * s * c) ≤ 69/100 * s ^ 2 := by
          have h3 : q c s * c ≤ 501/1000 * s :=
            le_trans (mul_le_of_le_one_right hq hc1) f.q_le
          nlinarith [mul_le_mul_of_nonneg_left h3 hs.le]
        linarith
      · have e : N c s t + B = (t - s) ^ 2 / (2 * s * c) := by rw [eN, eB]; field_simp; ring
        rw [e]
        exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hsc.le)
    · have eN := N_mid h a' (by linarith : t ≤ c)
      have eB : B = -N c s t := by rw [hB, hU0, eN]; field_simp; ring
      constructor
      · refine le_trans hmin ?_
        rw [eB]
        have h1 : s / 2 ≤ N c s t := by
          rw [eN, le_div_iff₀ hc0]
          nlinarith [mul_le_of_le_one_right hs.le hc1]
        have h2 := f.q_le
        linarith
      · rw [eB]; simp
  have nn := N_nn h (c := c) (s := s) t
  rw [eA]
  constructor
  · linarith [main.1]
  · linarith [main.2]

/-- **Lemma 5 (ii), (iii)** for every `t ≥ 0`. -/
theorem A_E {c s t : ℝ} (h : Tilt c s) (ht0 : 0 ≤ t) :
    315/1000 + 53/100 * min (q c s) (max (t - r c s) 0) ≤ Ab c s (-t) + Eb c s (-t) ∧
    315/1000 ≤ Ab c s (-t) / 2 + Eb c s (-t) := by
  have f := facts h
  have hs := h.s_pos
  have hs6 := h.s_le
  have hc := h.c_ge
  have hc0 := f.c_pos
  have hc1 := f.c_le
  have hq := f.q_nn
  have eA : ∀ t : ℝ, Ab c s (-t) = N c s t := fun t => by simp [Ab]
  have hmin : 53/100 * min (q c s) (max (t - r c s) 0) ≤ 53/100 * q c s := by
    have := min_le_left (q c s) (max (t - r c s) 0)
    linarith
  rcases le_total t (c - 3/4) with a | a
  · obtain ⟨k1, k2⟩ := low_range h ht0 a
    have nn := N_nn h (c := c) (s := s) t
    rw [← eA] at nn
    exact ⟨k1, by linarith⟩
  rcases le_total t c with b | b
  · set t0 := c - 3/4 with ht0'
    have h00 : 0 ≤ t0 := by rw [ht0']; linarith
    obtain ⟨_, k2⟩ := low_range h h00 le_rfl
    have hst : s ≤ t0 := by rw [ht0']; linarith
    have eN0 := N_mid h hst (by rw [ht0']; linarith : t0 ≤ c)
    have eNt := N_mid h (le_trans hst a) b
    have dA : N c s t - N c s t0 = (t - t0) / c := by rw [eNt, eN0]; ring
    have m1 := (N_step h (show 1 + t0 ≤ 1 + t by linarith)).1
    have m2 := (N_step h (show 3/4 + t0 ≤ 3/4 + t by linarith)).1
    have m3 := (N_step h (show 1/4 + t0 ≤ 1/4 + t by linarith)).2
    have e3 : 1/4 + t - (1/4 + t0) = t - t0 := by ring
    rw [e3] at m3
    have eE : ∀ t : ℝ, Eb c s (-t)
        = 26/100 * N c s (1 + t) + 24/100 * N c s (3/4 + t) - 1/2 * N c s (1/4 + t) := by
      intro t; unfold Eb; simp only [sub_neg_eq_add]
    have d0 : 0 ≤ (t - t0) / c := div_nonneg (by linarith) hc0.le
    have A0 : 53/100 * q c s + 315/1000 ≤ Ab c s (-t0) + Eb c s (-t0) := by
      -- at `t0` the area is `(t0 - s/2)/c` and `B = -A`
      have eU : max (c + s - 1 - t0) 0 = 0 := by
        rw [max_eq_right]; rw [ht0']; linarith
      have h1 : N c s (1 + t0) = 1 := by
        rw [N_top h (by linarith), max_eq_right (by rw [ht0']; linarith)]; simp
      have h2 := N_mid h (show s ≤ 3/4 + t0 by linarith) (show 3/4 + t0 ≤ c by rw [ht0']; linarith)
      have h3 := N_mid h (show s ≤ 1/4 + t0 by linarith) (show 1/4 + t0 ≤ c by rw [ht0']; linarith)
      have key : Ab c s (-t0) + Eb c s (-t0) - 315/1000
          = 74/100 * N c s t0 + 55/1000 * (1 / c - 1) := by
        rw [eA, eE, h1, h2, h3, eN0]
        field_simp
        ring
      have h4 : s / 2 ≤ N c s t0 := by
        rw [eN0, le_div_iff₀ hc0]
        have := mul_le_of_le_one_right hs.le hc1
        have : 3/2 * s ≤ t0 := by rw [ht0']; linarith
        linarith
      have h5 : 0 ≤ 55/1000 * (1 / c - 1) := by
        have : 1 ≤ 1 / c := by rw [le_div_iff₀ hc0]; linarith
        linarith
      have h6 := f.q_le
      linarith
    have nn := N_nn h (c := c) (s := s) t0
    rw [eA, eE] at k2 A0 ⊢
    constructor
    · linarith
    · linarith
  · have h1 : 96/100 ≤ N c s t := by
      have e := N_mid h (show s ≤ c by linarith) le_rfl
      have := (N_step h b).1
      have h2 : 96/100 ≤ (c - s/2) / c := by
        rw [le_div_iff₀ hc0]; linarith
      linarith
    have nnE := Eb_nn h (c := c) (s := s) (-t)
    have h2 := f.q_le
    rw [eA]
    constructor <;> linarith

/-- **(S)** for small tilt, in terms of the chord and area formulas. -/
theorem small_S {c s : ℝ} (h : Tilt c s) (b v : ℝ) (J : Finset ℤ) :
    ∑ j ∈ J, CM Lam c s b (v + j) ≤ Ab c s b + Eb c s b := by
  rcases le_total 0 b with hb | hb
  · have eA : Ab c s b = 0 := if_pos (by linarith)
    rw [eA, zero_add]
    rcases le_total b (3/4) with hb' | hb'
    · exact le_trans (T_nonneg h hb v J) (E_ge h hb hb')
    · have h1 := T_nonneg h hb v J
      have h2 : Lam b = 315/1000 := by
        have c1 : cl b = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
        have c2 : cl (b - 1/4) = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
        have c3 : cl (b - 1/2) = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
        unfold Lam; rw [c1, c2, c3]; norm_num
      linarith [Eb_nn h (c := c) (s := s) b]
  · have ht : 0 ≤ -b := by linarith
    have h1 := T_neg h ht v J
    have h2 := (A_E h ht).1
    rw [neg_neg] at h1 h2
    linarith

/-! ### Proposition 1 -/

theorem LamC_mono : Monotone LamC := by
  intro x y hxy
  have h1 := cl_mono hxy
  have h2 := cl_mono (show x - 1/4 ≤ y - 1/4 by linarith)
  have h3 := cl_mono (show x - 1/2 ≤ y - 1/2 by linarith)
  unfold LamC Lam
  linarith

/-- `λᶜ ≤ λ` on a chord. -/
theorem CMC_le {c s b u : ℝ} : CM LamC c s b u ≤ CM Lam c s b u := by
  unfold CM
  rcases le_total (lo c s u) (hi c s u) with a | a
  · refine max_le_max le_rfl ?_
    have := cl_mono (show b + lo c s u ≤ b + hi c s u by linarith)
    unfold LamC; linarith
  · have := LamC_mono (show b + hi c s u ≤ b + lo c s u by linarith)
    rw [max_eq_left (by linarith)]
    exact le_max_left _ _

theorem CMC_le_const {c s b u : ℝ} : CM LamC c s b u ≤ 285/1000 := by
  refine max_le (by norm_num) ?_
  have h1 : LamC (b + hi c s u) ≤ 285/1000 := by
    have : LamC (b + hi c s u)
        = 41/100 * cl (b + hi c s u) + 45/100 * cl (b + hi c s u - 1/4)
          + 28/100 * cl (b + hi c s u - 1/2) := by unfold LamC Lam; ring
    rw [this]
    linarith [cl_le (b + hi c s u), cl_le (b + hi c s u - 1/4), cl_le (b + hi c s u - 1/2)]
  have h2 : 0 ≤ LamC (b + lo c s u) := by
    have : LamC (b + lo c s u)
        = 41/100 * cl (b + lo c s u) + 45/100 * cl (b + lo c s u - 1/4)
          + 28/100 * cl (b + lo c s u - 1/2) := by unfold LamC Lam; ring
    rw [this]
    linarith [cl_nn (b + lo c s u), cl_nn (b + lo c s u - 1/4), cl_nn (b + lo c s u - 1/2)]
  linarith

/-- Mass on the vertical lines `x = j`, `j ∈ J`, for the square with lowest height `b` and
leftmost abscissa `xl`. -/
noncomputable def T1 (c s b xl : ℝ) (J : Finset ℕ) : ℝ :=
  ∑ j ∈ J, CM (if j = 0 then LamC else Lam) c s b (j - xl)

/-- Mass on the horizontal lines `y = i`, `i ∈ I`: the chord at height `i - b` above the lowest
vertex is given by formula (1) at offset `c + s - (i - b)`. -/
noncomputable def T2 (c s b xl : ℝ) (I : Finset ℕ) : ℝ :=
  ∑ i ∈ I, CM (if i = 0 then LamC else Lam) c s xl (c + s - (i - b))

theorem dens_le (j : ℕ) (c s b u : ℝ) :
    CM (if j = 0 then LamC else Lam) c s b u ≤ CM Lam c s b u := by
  split_ifs
  · exact CMC_le
  · exact le_rfl

theorem T1_le_sum (c s b xl : ℝ) (J : Finset ℕ) :
    T1 c s b xl J ≤ ∑ j ∈ J.image (fun n : ℕ => (n:ℤ)), CM Lam c s b (-xl + j) := by
  rw [Finset.sum_image (fun _ _ _ _ e => Nat.cast_injective e)]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : (j:ℝ) - xl = -xl + ((j:ℤ):ℝ) := by push_cast; ring
  rw [e]; exact dens_le _ _ _ _ _

theorem T2_le_sum (c s b xl : ℝ) (I : Finset ℕ) :
    T2 c s b xl I ≤ ∑ j ∈ I.image (fun n : ℕ => -(n:ℤ)), CM Lam c s xl (c + s + b + j) := by
  rw [Finset.sum_image (fun _ _ _ _ e => Nat.cast_injective (neg_injective e))]
  refine Finset.sum_le_sum fun j _ => ?_
  have e : c + s - ((j:ℝ) - b) = c + s + b + ((-(j:ℤ) : ℤ) : ℝ) := by push_cast; ring
  rw [e]; exact dens_le _ _ _ _ _

/-- Lines beyond height `3/4` carry nothing. -/
theorem high {c s b xl : ℝ} (h : Tilt c s) (hb : 3/4 ≤ b) (J : Finset ℕ) : T1 c s b xl J ≤ 0 := by
  have h2 : Lam b = 315/1000 := by
    have c1 : cl b = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
    have c2 : cl (b - 1/4) = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
    have c3 : cl (b - 1/2) = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
    unfold Lam; rw [c1, c2, c3]; norm_num
  have := T_nonneg h (show 0 ≤ b by linarith) (-xl) (J.image (fun n : ℕ => (n:ℤ)))
  linarith [T1_le_sum c s b xl J]

theorem high2 {c s b xl : ℝ} (h : Tilt c s) (hb : 3/4 ≤ xl) (I : Finset ℕ) :
    T2 c s b xl I ≤ 0 := by
  have h2 : Lam xl = 315/1000 := by
    have c1 : cl xl = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
    have c2 : cl (xl - 1/4) = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
    have c3 : cl (xl - 1/2) = 1/4 := by unfold cl; rw [min_eq_right (by linarith)]; norm_num
    unfold Lam; rw [c1, c2, c3]; norm_num
  have := T_nonneg h (show 0 ≤ xl by linarith) (c + s + b) (I.image (fun n : ℕ => -(n:ℤ)))
  linarith [T2_le_sum c s b xl I]

set_option maxHeartbeats 4000000 in
-- long chain of linear-arithmetic steps
/-- The key step of Proposition 1, inequality (4). -/
theorem key4 {c s t t' σ : ℝ} (h : Tilt c s) (ht : 0 < t) (ht1 : t < c + s - 1) (ht' : 0 < t')
    (ht'1 : t' < c + s - 1) (hσ : σ = cl (s - t' + t / m c s) - cl (s - t' - t * m c s)) :
    53/100 * min (q c s) (t - r c s) + 53/100 * min (q c s) (t' - r c s)
      ≤ 24/100 * (t ^ 2 / (2 * s * c)) + 24/100 * (t' ^ 2 / (2 * s * c)) + 12/100 * σ := by
  have f := facts h
  have hs := h.s_pos
  have hs6 := h.s_le
  have hc := h.c_ge
  have hc0 := f.c_pos
  have hc1 := f.c_le
  have hq := f.q_nn
  have hr := f.r_ge
  have hm0 : 0 < m c s := lt_of_lt_of_le hs f.m_ge
  have htm : 0 ≤ t * m c s := mul_nonneg ht.le hm0.le
  have htm' : 0 ≤ t / m c s := div_nonneg ht.le hm0.le
  have hsc : 0 < 2 * s * c := by positivity
  have hts : t < s := by linarith
  have ht's : t' < s := by linarith
  have hσ0 : 0 ≤ σ := by
    rw [hσ]; exact sub_nonneg.2 (cl_mono (by linarith))
  have sq0 : ∀ x : ℝ, 0 ≤ 24/100 * (x ^ 2 / (2 * s * c)) := fun x =>
    mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) hsc.le)
  have neg : ∀ x : ℝ, 53/100 * min (q c s) (x - r c s) ≤ 53/100 * (x - r c s) := fun x => by
    have := min_le_right (q c s) (x - r c s); linarith
  -- `h(x) ≤ .16 s`
  have hmax : ∀ x : ℝ, 0 ≤ x →
      53/100 * min (q c s) (x - r c s) - 24/100 * (x ^ 2 / (2 * s * c)) ≤ 16/100 * s := by
    intro x hx
    have erq : r c s + q c s = (1 - s) * m c s := by unfold r; ring
    have esq : 24/100 * (x ^ 2 / (2 * s * c)) = 12/100 * x ^ 2 / (s * c) := by field_simp; ring
    have atmax : 53/100 * q c s - 12/100 * (r c s + q c s) ^ 2 / (s * c) ≤ 16/100 * s := by
      have h1 : 106/1000 * s ≤ 12/100 * (r c s + q c s) ^ 2 / (s * c) := by
        rw [le_div_iff₀ (mul_pos hs hc0), erq]
        have e : (1 - s) * m c s = (1 - s) * s / c := by unfold m; ring
        rw [e, div_pow]
        have e2 : 12/100 * (((1 - s) * s) ^ 2 / c ^ 2) = 12/100 * ((1 - s) * s) ^ 2 / c ^ 2 := by
          ring
        rw [e2, le_div_iff₀ (by positivity)]
        have h2 : c ^ 3 ≤ 1 := pow_le_one₀ hc0.le hc1
        have h3 : (94/100 : ℝ) ^ 2 ≤ (1 - s) ^ 2 := pow_le_pow_left₀ (by norm_num) (by linarith) 2
        have h4 : 106/1000 * c ^ 3 ≤ 12/100 * (1 - s) ^ 2 := by nlinarith
        have h5 := mul_le_mul_of_nonneg_left h4 (sq_nonneg s)
        nlinarith [h5]
      linarith [f.q_le]
    rw [esq]
    rcases le_total (r c s + q c s) x with a | a
    · have h1 : 12/100 * (r c s + q c s) ^ 2 / (s * c) ≤ 12/100 * x ^ 2 / (s * c) := by
        refine div_le_div_of_nonneg_right ?_ (mul_pos hs hc0).le
        have h0 : 0 ≤ r c s + q c s := by linarith
        have := pow_le_pow_left₀ h0 a 2
        linarith
      have := min_le_left (q c s) (x - r c s)
      linarith
    · have h1 : 53/100 * (x - r c s) - 12/100 * x ^ 2 / (s * c)
          ≤ 53/100 * q c s - 12/100 * (r c s + q c s) ^ 2 / (s * c) := by
        have e : (53/100 * q c s - 12/100 * (r c s + q c s) ^ 2 / (s * c))
            - (53/100 * (x - r c s) - 12/100 * x ^ 2 / (s * c))
            = (r c s + q c s - x) * (53/100 - 12/100 * (r c s + q c s + x) / (s * c)) := by
          field_simp; ring
        have h2 : 12/100 * (r c s + q c s + x) / (s * c) ≤ 53/100 := by
          rw [div_le_iff₀ (mul_pos hs hc0)]
          have h3 : r c s + q c s ≤ 61/60 * s := by
            rw [erq]
            have : m c s ≤ 61/60 * s := by
              have h4 := f.m_c
              nlinarith
            nlinarith
          have h5 : s * (998/1000) ≤ s * c := mul_le_mul_of_nonneg_left hc hs.le
          have h6 : x ≤ 2 * s := by linarith
          nlinarith
        have := mul_nonneg (show 0 ≤ r c s + q c s - x by linarith)
          (show 0 ≤ 53/100 - 12/100 * (r c s + q c s + x) / (s * c) by linarith)
        linarith
      have := neg x
      linarith
  have h16t := hmax t ht.le
  have h16t' := hmax t' ht'.le
  -- if `t > r` the chord contains `(s, 1/4)`
  have big : ∀ x y : ℝ, r c s < x → 0 ≤ x → 0 ≤ y → y < s →
      19/100 ≤ cl (s - y + x / m c s) - cl (s - y - x * m c s) := by
    intro x y hx hx0 hy0 hys
    have h1 : 44/100 ≤ x / m c s := by
      rw [le_div_iff₀ hm0]
      have h2 : 44/100 * m c s ≤ r c s := by
        have h3 := f.m_q
        have h4 : m c s * (1/2 - s) ≤ r c s := by
          unfold r; linarith
        nlinarith
      linarith
    have h5 : cl (s - y + x / m c s) = 1/4 := by
      unfold cl; rw [min_eq_right (by linarith)]; norm_num
    have h6 : cl (s - y - x * m c s) ≤ cl s :=
      cl_mono (by linarith [mul_nonneg hx0 hm0.le])
    have h7 : cl s = s := by
      unfold cl; rw [min_eq_left (by linarith), max_eq_right hs.le]
    linarith
  have s0 := sq0 t
  have s0' := sq0 t'
  rcases le_or_gt t (r c s) with a | a
  · rcases le_or_gt t' (r c s) with b | b
    · have := neg t
      have := neg t'
      linarith
    · have h1 := neg t
      -- `t ≤ r < t'`
      have need : 16/100 * s ≤ 53/100 * (r c s - t) + 12/100 * σ := by
        rcases le_total t (s/10) with d | d
        · linarith
        have hσ1 : cl (t / m c s) - s ≤ σ := by
          have h2 : cl (t / m c s) ≤ cl (s - t' + t / m c s) := cl_mono (by linarith)
          have h3 : cl (s - t' - t * m c s) ≤ cl s := cl_mono (by linarith)
          have h4 : cl s = s := by
            unfold cl; rw [min_eq_left (by linarith), max_eq_right hs.le]
          rw [hσ]; linarith
        rcases le_total (t / m c s) (1/4) with e | e
        · have h5 : cl (t / m c s) = t / m c s := by
            unfold cl; rw [min_eq_left e, max_eq_right htm']
          have h6 : 2 * (t - s/10) ≤ t / m c s - s / 10 / m c s := by
            have e' : t / m c s - s / 10 / m c s = (t - s/10) / m c s := by ring
            rw [e', le_div_iff₀ hm0]
            have := f.m_le
            nlinarith
          have h7 : s / 10 / m c s = c / 10 := by unfold m; field_simp
          rw [h5] at hσ1
          linarith
        · have h5 : cl (t / m c s) = 1/4 := by
            unfold cl; rw [min_eq_right e]; norm_num
          linarith
      linarith
  · have h1 := big t t' a ht.le ht'.le ht's
    rw [← hσ] at h1
    linarith

/-- **Proposition 1**: (C') for small tilt. -/
theorem small_C {c s : ℝ} (h : Tilt c s) (b xl : ℝ) (hmin : b < 0 ∨ xl < 0) (J I : Finset ℕ)
    (h1 : 0 < T1 c s b xl J) (h2 : 0 < T2 c s b xl I) :
    T1 c s b xl J + T2 c s b xl I
      ≤ (Ab c s b / 2 + Eb c s b) + (Ab c s xl / 2 + Eb c s xl) := by
  have f := facts h
  have hs := h.s_pos
  have hs6 := h.s_le
  have hc := h.c_ge
  have hc1 := f.c_le
  have hq := f.q_nn
  have hb : b < 3/4 := by
    by_contra hh
    exact absurd h1 (not_lt.2 (high h (le_of_not_gt hh) J))
  have hxl : xl < 3/4 := by
    by_contra hh
    exact absurd h2 (not_lt.2 (high2 h (le_of_not_gt hh) I))
  have hcs : c + s < 11/10 := by linarith
  have A0 : ∀ x : ℝ, 0 ≤ x → Ab c s x = 0 := fun x hx => if_pos (by linarith)
  have T1s := T1_le_sum c s b xl J
  have T2s := T2_le_sum c s b xl I
  rcases le_or_gt 0 b with b0 | b0
  · have x0 : xl < 0 := by
      rcases hmin with a | a
      · linarith
      · exact a
    -- only the line `y = 1` can meet `Q`
    have hT2 : T2 c s b xl I ≤ 315/1000 := by
      have hz : ∀ i ∈ I, i ≠ 1 → CM (if i = 0 then LamC else Lam) c s xl (c + s - (i - b)) = 0 := by
        intro i _ hi1
        have hmono : Monotone (if i = 0 then LamC else Lam) := by
          split_ifs
          · exact LamC_mono
          · exact Lam_mono
        refine CM_zero hmono h ?_
        rcases Nat.lt_or_ge i 1 with a | a
        · have : i = 0 := by omega
          subst this
          right; push_cast; linarith
        · have : 2 ≤ i := by omega
          have : (2:ℝ) ≤ i := by exact_mod_cast this
          left; linarith
      have hsum : T2 c s b xl I ≤ CM Lam c s xl (c + s - (1 - b)) := by
        by_cases m1 : 1 ∈ I
        · unfold T2
          rw [Finset.sum_eq_single_of_mem 1 m1 hz]
          simp
        · unfold T2
          rw [Finset.sum_eq_zero (fun i hi => hz i hi (fun e => m1 (e ▸ hi)))]
          exact CM_nn _ _ _ _ _
      have := single h xl (c + s - (1 - b))
      linarith [Lam_nn xl]
    have hA := (A_E h (t := -xl) (by linarith)).2
    rw [neg_neg] at hA
    have hT1 := T_nonneg h b0 (-xl) (J.image (fun n : ℕ => (n:ℤ)))
    have hE := E_ge h b0 hb.le
    rw [A0 b b0]
    linarith
  rcases le_or_gt 0 xl with x0 | x0
  · have hT1 : T1 c s b xl J ≤ 315/1000 := by
      have hz : ∀ j ∈ J, j ≠ 1 → CM (if j = 0 then LamC else Lam) c s b (j - xl) = 0 := by
        intro j _ hj1
        have hmono : Monotone (if j = 0 then LamC else Lam) := by
          split_ifs
          · exact LamC_mono
          · exact Lam_mono
        refine CM_zero hmono h ?_
        rcases Nat.lt_or_ge j 1 with a | a
        · have : j = 0 := by omega
          subst this
          left; push_cast; linarith
        · have : 2 ≤ j := by omega
          have : (2:ℝ) ≤ j := by exact_mod_cast this
          right; linarith
      have hsum : T1 c s b xl J ≤ CM Lam c s b (1 - xl) := by
        by_cases m1 : 1 ∈ J
        · unfold T1
          rw [Finset.sum_eq_single_of_mem 1 m1 hz]
          simp
        · unfold T1
          rw [Finset.sum_eq_zero (fun j hj => hz j hj (fun e => m1 (e ▸ hj)))]
          exact CM_nn _ _ _ _ _
      have h3 := single h b (1 - xl)
      have h4 : Lam b = 0 := by
        rw [Lam_low b (by linarith), max_eq_right b0.le, mul_zero]
      linarith
    have hA := (A_E h (t := -b) (by linarith)).2
    rw [neg_neg] at hA
    have hT2 := T_nonneg h x0 (c + s + b) (I.image (fun n : ℕ => -(n:ℤ)))
    have hE := E_ge h x0 hxl.le
    rw [A0 xl x0]
    linarith
  -- both negative
  obtain ⟨t, et⟩ : ∃ t, b = -t := ⟨-b, by ring⟩
  obtain ⟨t', et'⟩ : ∃ t', xl = -t' := ⟨-xl, by ring⟩
  subst et et'
  have t0 : 0 < t := by linarith
  have t0' : 0 < t' := by linarith
  have hqs : q c s ≤ 301/10000 := by linarith [f.q_le]
  have T1b := T_neg h t0.le (- -t') (J.image (fun n : ℕ => (n:ℤ)))
  have T2b := T_neg h t0'.le (c + s + -t) (I.image (fun n : ℕ => -(n:ℤ)))
  have bnd : ∀ x : ℝ, 53/100 * min (q c s) (max (x - r c s) 0) ≤ 16/1000 := fun x => by
    have := min_le_left (q c s) (max (x - r c s) 0); linarith
  have A1 := (A_E h t0.le).2
  have A2 := (A_E h t0'.le).2
  rcases le_or_gt (c + s - 1) t' with a | a
  · -- only the line `x = 0` meets `Q`
    have hT1 : T1 c s (-t) (-t') J ≤ 285/1000 := by
      have hz : ∀ j ∈ J, j ≠ 0 →
          CM (if j = 0 then LamC else Lam) c s (-t) (j - -t') = 0 := by
        intro j _ hj
        rw [if_neg hj]
        refine CM_zero Lam_mono h (Or.inr ?_)
        have : (1:ℝ) ≤ j := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hj
        linarith
      unfold T1
      by_cases m0 : 0 ∈ J
      · rw [Finset.sum_eq_single_of_mem 0 m0 hz, if_pos rfl]
        exact CMC_le_const
      · rw [Finset.sum_eq_zero (fun j hj => hz j hj (fun e => m0 (e ▸ hj)))]
        norm_num
    linarith [bnd t']
  rcases le_or_gt (c + s - 1) t with a' | a'
  · have hT2 : T2 c s (-t) (-t') I ≤ 285/1000 := by
      have hz : ∀ i ∈ I, i ≠ 0 →
          CM (if i = 0 then LamC else Lam) c s (-t') (c + s - (i - -t)) = 0 := by
        intro i _ hi0
        rw [if_neg hi0]
        refine CM_zero Lam_mono h (Or.inl ?_)
        have : (1:ℝ) ≤ i := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hi0
        linarith
      unfold T2
      by_cases m0 : 0 ∈ I
      · rw [Finset.sum_eq_single_of_mem 0 m0 hz, if_pos rfl]
        exact CMC_le_const
      · rw [Finset.sum_eq_zero (fun i hi => hz i hi (fun e => m0 (e ▸ hi)))]
        norm_num
    linarith [bnd t]
  -- main case: two lines on each side
  set u := c + s - 1 - t with hu
  have u0 : 0 < u := by linarith
  have u1 : u < c + s - 1 := by linarith
  set σ := cl (s - t' + t / m c s) - cl (s - t' - t * m c s) with hσ
  have hT1 : T1 c s (-t) (-t') J ≤ 315/1000 + 53/100 * min (q c s) (t - r c s) := by
    have hz : ∀ j ∈ J, j ∉ ({0, 1} : Finset ℕ) →
        CM (if j = 0 then LamC else Lam) c s (-t) (j - -t') = 0 := by
      intro j _ hj
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
      rw [if_neg hj.1]
      refine CM_zero Lam_mono h (Or.inr ?_)
      have : 2 ≤ j := by omega
      have : (2:ℝ) ≤ j := by exact_mod_cast this
      linarith
    have hle : T1 c s (-t) (-t') J
        ≤ ∑ j ∈ ({0, 1} : Finset ℕ), CM (if j = 0 then LamC else Lam) c s (-t) (j - -t') := by
      unfold T1
      rw [← Finset.sum_filter_of_ne (p := fun j => j ∈ ({0, 1} : Finset ℕ))
        (fun j hj hne => by_contra fun c' => hne (hz j hj c'))]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => (Finset.mem_filter.1 hj).2) (fun _ _ _ => CM_nn _ _ _ _ _)
    rw [Finset.sum_pair (by norm_num)] at hle
    simp only [if_true, one_ne_zero, if_false, Nat.cast_zero, Nat.cast_one] at hle
    have e1 : (0:ℝ) - -t' = t' := by ring
    have e2 : (1:ℝ) - -t' = t' + 1 := by ring
    rw [e1, e2] at hle
    have k := two_neg h t0' a t0.le
    have k2 := CMC_le (c := c) (s := s) (b := -t) (u := t')
    linarith
  have hT2 : T2 c s (-t) (-t') I
      ≤ 315/1000 + 53/100 * min (q c s) (t' - r c s) - 12/100 * σ := by
    have hz : ∀ i ∈ I, i ∉ ({0, 1} : Finset ℕ) →
        CM (if i = 0 then LamC else Lam) c s (-t') (c + s - (i - -t)) = 0 := by
      intro i _ hi2
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi2
      rw [if_neg hi2.1]
      refine CM_zero Lam_mono h (Or.inl ?_)
      have : 2 ≤ i := by omega
      have : (2:ℝ) ≤ i := by exact_mod_cast this
      linarith
    have hle : T2 c s (-t) (-t') I
        ≤ ∑ i ∈ ({0, 1} : Finset ℕ),
            CM (if i = 0 then LamC else Lam) c s (-t') (c + s - (i - -t)) := by
      unfold T2
      rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ ({0, 1} : Finset ℕ))
        (fun i hi hne => by_contra fun c' => hne (hz i hi c'))]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun i hi => (Finset.mem_filter.1 hi).2) (fun _ _ _ => CM_nn _ _ _ _ _)
    rw [Finset.sum_pair (by norm_num)] at hle
    simp only [if_true, one_ne_zero, if_false, Nat.cast_zero, Nat.cast_one] at hle
    have e1 : c + s - (0 - -t) = u + 1 := by rw [hu]; ring
    have e2 : c + s - (1 - -t) = u := by rw [hu]; ring
    rw [e1, e2] at hle
    have k := two_neg h u0 u1 t0'.le
    -- the loss `λ - λᶜ = .12` on the part of the chord of `y = 0` with `0 ≤ x ≤ 1/4`
    obtain ⟨l1, h1', l2, e3, e4, e5, e6, a1, a2, a3, a4, a5, a6⟩ := two_chords h u0 u1
    have loeq : lo c s (u + 1) = s - t * m c s := by
      have f1 : (u + 1 - s) * m c s = s - t * m c s := by
        have hm := f.m_c
        have hu' := h.unit
        have : (c - t - s + s) = c - t := by ring
        rw [hu]
        have : (c + s - 1 - t + 1 - s) = c - t := by ring
        rw [this]
        linear_combination hm
      have f2 : c - (u + 1) * c / s ≤ 0 := by
        have : c ≤ (u + 1) * c / s := by
          rw [le_div_iff₀ hs]; nlinarith [f.c_pos]
        linarith
      have f3 : 0 ≤ (u + 1 - s) * m c s :=
        mul_nonneg (by linarith) (le_trans hs.le f.m_ge)
      unfold lo
      rw [max_eq_right (le_trans f2 f3), f1]
    have hieq : hi c s (u + 1) = s + t / m c s := by
      have f1 : c + s - (u + 1 - c) * c / s = s + t / m c s := by
        have hu' := h.unit
        have hc0 := f.c_pos.ne'
        unfold m
        rw [hu]
        field_simp
        ring
      rw [e6, ← f1, ← e6]
      unfold hi
      refine min_eq_right ?_
      rw [f1]
      have hm0 : 0 < m c s := lt_of_lt_of_le hs f.m_ge
      have g1 : t / m c s ≤ c := by
        rw [div_le_iff₀ hm0, mul_comm, f.m_c]; linarith
      have g2 : s ≤ (u + 1) * m c s := by
        have := mul_le_mul_of_nonneg_right (show 1 ≤ u + 1 by linarith) hm0.le
        linarith [f.m_ge]
      linarith
    have line0 : CM LamC c s (-t') (u + 1) = CM Lam c s (-t') (u + 1) - 12/100 * σ := by
      have hm0 : 0 < m c s := lt_of_lt_of_le hs f.m_ge
      have o : lo c s (u + 1) ≤ hi c s (u + 1) := by
        rw [loeq, hieq]
        linarith [mul_nonneg t0.le hm0.le, div_nonneg t0.le hm0.le]
      have o' : -t' + lo c s (u + 1) ≤ -t' + hi c s (u + 1) := by linarith
      have m1 := Lam_mono o'
      have m2 := LamC_mono o'
      have eσ : σ = cl (-t' + hi c s (u + 1)) - cl (-t' + lo c s (u + 1)) := by
        rw [hσ, loeq, hieq]; congr 2 <;> ring
      unfold CM
      rw [max_eq_right (by linarith), max_eq_right (by linarith), eσ]
      unfold LamC; ring
    rw [line0] at hle
    linarith
  have K := key4 h t0 (by linarith) t0' a hσ
  have low1 := (low_range h t0.le (by linarith : t ≤ c - 3/4)).2
  have low2 := (low_range h t0'.le (by linarith : t' ≤ c - 3/4)).2
  have eA : ∀ x : ℝ, 0 ≤ x → x ≤ s → Ab c s (-x) = x ^ 2 / (2 * s * c) := fun x a b => by
    unfold Ab; rw [neg_neg]; exact N_low a b
  rw [eA t t0.le (by linarith)] at low1 ⊢
  rw [eA t' t0'.le (by linarith)] at low2 ⊢
  linarith

end SquareCover.Small
