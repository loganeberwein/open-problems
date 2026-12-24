import TypeB.Rolle

/-!
# Step 4: the real part never vanishes on the imaginary axis
-/

namespace TypeB

open Polynomial Finset Set Filter Topology Complex

variable (s : ℝ)

/-- `N_n` over `ℂ` -/
noncomputable def NC (n : ℕ) : ℂ[X] := (N s n).map (algebraMap ℝ ℂ)

/-- `h_n` as a function of a complex variable -/
noncomputable def Hc (n : ℕ) (w : ℂ) : ℂ :=
  if n = 0 then (w + s)⁻¹
  else w * (NC s n).eval w / ((w + s) ^ (n + 1) * (w ^ 2 + s) ^ (n - 1))

variable {s}

theorem NC_succ {n : ℕ} (hn : 1 ≤ n) (w : ℂ) :
    (NC s (n + 1)).eval w =
      (w + s) * ((n:ℂ) * s * (w ^ 2 - 1) * (NC s n).eval w
        - ((1:ℂ) + s) / 2 * (w ^ 2 + s) * ((NC s n).eval w + w * (derivative (NC s n)).eval w)
        + 2 * (((1:ℂ) + s) / 2) * ((n:ℂ) - 1) * w ^ 2 * (NC s n).eval w)
      + ((1:ℂ) + s) / 2 * ((n:ℂ) + 1) * w * (w ^ 2 + s) * (NC s n).eval w := by
  unfold NC
  rw [N_succ s hn, step, derivative_map]
  simp only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_one, map_C, map_X, eval_add, eval_sub, eval_mul, eval_pow, eval_one, eval_C,
    eval_X, Complex.coe_algebraMap]
  push_cast
  ring

/-- the recursion for `h_n` over `ℂ` -/
theorem Hc_rec (n : ℕ) {w : ℂ} (h1 : w + s ≠ 0) (h2 : w ^ 2 + s ≠ 0) :
    ∃ d, HasDerivAt (Hc s n) d w ∧
      Hc s (n + 1) w = (n:ℂ) * s * (w ^ 2 - 1) / (w ^ 2 + s) * Hc s n w
        - ((1:ℂ) + s) / 2 * w * d := by
  rcases n with _ | m
  · have e0 : Hc s 0 = fun w : ℂ => (w + s)⁻¹ := by funext x; simp [Hc]
    have e1 : Hc s 1 w = w * (((1:ℂ) + s) / 2) / (w + s) ^ 2 := by
      simp [Hc, NC, N]
    refine ⟨-1 / (w + s) ^ 2, ?_, ?_⟩
    · rw [e0]
      exact ((hasDerivAt_id w).add_const (s:ℂ)).inv h1
    · rw [e1]
      simp only [Nat.cast_zero, zero_mul, zero_div, zero_sub]
      field_simp
  · set P := NC s (m + 1) with hP
    have e1 : Hc s (m + 1) = fun w => w * P.eval w / ((w + s) ^ (m + 2) * (w ^ 2 + s) ^ m) := by
      funext x; simp [Hc, hP]
    have dden : HasDerivAt (fun w : ℂ => (w + s) ^ (m + 2) * (w ^ 2 + s) ^ m)
        ((w + s) ^ (m + 2) * (w ^ 2 + s) ^ m *
          (((m:ℂ) + 2) / (w + s) + 2 * (m:ℂ) * w / (w ^ 2 + s))) w := by
      have a := ((hasDerivAt_id w).add_const (s:ℂ)).pow (m + 2)
      have b := ((hasDerivAt_pow 2 w).add_const (s:ℂ)).pow m
      refine (a.mul b).congr_deriv ?_
      have eb : (m:ℂ) * (w ^ 2 + s) ^ (m - 1) * ((2:ℕ) * w ^ (2 - 1))
          = (w ^ 2 + s) ^ m * (2 * (m:ℂ) * w / (w ^ 2 + s)) := by
        rcases m with _ | j
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]
          push_cast
          field_simp
          ring
      have ea : ((m + 2 : ℕ) : ℂ) * (id w + s) ^ (m + 2 - 1) * 1
          = (w + s) ^ (m + 2) * (((m:ℂ) + 2) / (w + s)) := by
        rw [show m + 2 - 1 = m + 1 from rfl, pow_succ (w + s) (m + 1), id]
        push_cast
        field_simp
      simp only [Pi.pow_apply, id_eq] at ea ⊢
      rw [eb, ea]
      ring
    have dnum := (hasDerivAt_id w).mul (P.hasDerivAt w)
    have hden : (w + s) ^ (m + 2) * (w ^ 2 + s) ^ m ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ h1) (pow_ne_zero _ h2)
    refine ⟨_, by rw [e1]; exact dnum.div dden hden, ?_⟩
    have e2 : Hc s (m + 1 + 1) w
        = w * (NC s (m + 1 + 1)).eval w / ((w + s) ^ (m + 3) * (w ^ 2 + s) ^ (m + 1)) := by
      simp [Hc]
    rw [e2, e1, NC_succ (by omega : 1 ≤ m + 1), ← hP]
    simp only [id_eq, Pi.mul_apply]
    have e3 : (w + s) ^ (m + 3) = (w + s) ^ (m + 2) * (w + s) := pow_succ _ _
    have e4 : (w ^ 2 + s) ^ (m + 1) = (w ^ 2 + s) ^ m * (w ^ 2 + s) := pow_succ _ _
    rw [e3, e4]
    have ha := pow_ne_zero (m + 2) h1
    have hb := pow_ne_zero m h2
    generalize (w + s) ^ (m + 2) = α at ha ⊢
    generalize (w ^ 2 + s) ^ m = β at hb ⊢
    push_cast
    field_simp
    ring

/-- `Re h_n(iη)` -/
noncomputable def p (s : ℝ) (n : ℕ) (η : ℝ) : ℝ := (Hc s n (I * η)).re

variable (hs : 0 < s)
include hs

theorem I_mul_add_ne (η : ℝ) : I * η + s ≠ 0 := by
  intro h
  have := congrArg Complex.re h
  simp at this
  exact hs.ne' this

omit hs in
theorem sq_add_eq (η : ℝ) : (I * η) ^ 2 + s = ((s - η ^ 2 : ℝ) : ℂ) := by
  rw [mul_pow, I_sq]; push_cast; ring

/-- the recursion for `Re h_n(iη)` -/
theorem p_rec (n : ℕ) {η : ℝ} (hη : s - η ^ 2 ≠ 0) :
    ∃ d, HasDerivAt (p s n) d η ∧
      p s (n + 1) η = (n:ℝ) * s * (-η ^ 2 - 1) / (s - η ^ 2) * p s n η - (1 + s) / 2 * η * d := by
  have h2 : (I * η) ^ 2 + s ≠ 0 := by
    rw [sq_add_eq]; exact_mod_cast hη
  obtain ⟨d, hd, hrec⟩ := Hc_rec (s := s) n (I_mul_add_ne hs η) h2
  have h1 : HasDerivAt (fun t : ℝ => Hc s n (I * t)) (d * I) η := by
    have := (hd.comp (η:ℂ) (by simpa using (hasDerivAt_id (η:ℂ)).const_mul I)).comp_ofReal
    exact this
  have h3 : HasDerivAt (p s n) (d * I).re η := reCLM.hasFDerivAt.comp_hasDerivAt η h1
  refine ⟨_, h3, ?_⟩
  unfold p
  rw [hrec]
  have e1 : (n:ℂ) * s * ((I * η) ^ 2 - 1) / ((I * η) ^ 2 + s)
      = (((n:ℝ) * s * (-η ^ 2 - 1) / (s - η ^ 2) : ℝ) : ℂ) := by
    rw [sq_add_eq, mul_pow, I_sq]; push_cast; ring
  have e2 : ((1:ℂ) + s) / 2 * (I * η) * d = (((1 + s) / 2 * η : ℝ) : ℂ) * (d * I) := by
    push_cast; ring
  rw [e1, e2, sub_re, re_ofReal_mul, re_ofReal_mul]

omit hs

/-! ## The variable `a` and the derivatives of `e` -/


noncomputable def av (s η : ℝ) : ℝ := u s η
noncomputable def RR (s η : ℝ) : ℝ := av s η * (s ^ 2 + η ^ 2)
noncomputable def gam (s η : ℝ) : ℝ := -s * av s η * (η ^ 2 - s)
/-- `R'` -/
noncomputable def RR' (s η : ℝ) : ℝ := av s η * s * (η ^ 2 - s) / (k s * η)
noncomputable def ev (s : ℝ) (n : ℕ) (η : ℝ) : ℝ := p s n η / gam s η ^ n

include hs

omit hs in
theorem av_pos {η : ℝ} (h : 0 < η) : 0 < av s η := u_pos h

theorem hasDerivAt_av {η : ℝ} (h : 0 < η) : HasDerivAt (av s) (-(av s η) / (k s * η)) η :=
  hasDerivAt_u hs h

theorem RR_pos {η : ℝ} (h : 0 < η) : 0 < RR s η := by
  have := av_pos (s := s) h
  have : 0 < s ^ 2 + η ^ 2 := by positivity
  unfold RR; positivity

theorem hasDerivAt_RR {η : ℝ} (h : 0 < η) : HasDerivAt (RR s) (RR' s η) η := by
  have := (hasDerivAt_av hs h).mul ((hasDerivAt_pow 2 η).const_add (s ^ 2))
  refine this.congr_deriv ?_
  have h3 := h.ne'
  have h2 : 1 + s ≠ 0 := by linarith
  unfold RR' k
  push_cast
  field_simp
  ring

theorem RR'_ne {η : ℝ} (h : 0 < η) (hq : s - η ^ 2 ≠ 0) : RR' s η ≠ 0 := by
  unfold RR'
  have h1 := (av_pos (s := s) h).ne'
  have h2 : η ^ 2 - s ≠ 0 := fun e => hq (by linarith)
  exact div_ne_zero (mul_ne_zero (mul_ne_zero h1 hs.ne') h2) (mul_ne_zero (k_pos hs).ne' h.ne')

theorem gam_ne {η : ℝ} (h : 0 < η) (hq : s - η ^ 2 ≠ 0) : gam s η ≠ 0 := by
  have h2 : η ^ 2 - s ≠ 0 := fun e => hq (by linarith)
  unfold gam
  exact mul_ne_zero (mul_ne_zero (neg_ne_zero.2 hs.ne') (av_pos h).ne') h2

/-- `(d/dR)^n` raises the index -/
theorem hasDerivAt_ev (n : ℕ) {η : ℝ} (h : 0 < η) (hq : s - η ^ 2 ≠ 0) :
    HasDerivAt (ev s n) (RR' s η * ev s (n + 1) η) η := by
  obtain ⟨d, hd, hrec⟩ := p_rec hs n hq
  have hg : HasDerivAt (gam s)
      (-s * (-(av s η) / (k s * η) * (η ^ 2 - s) + av s η * (2 * η))) η := by
    have := ((hasDerivAt_av hs h).mul ((hasDerivAt_pow 2 η).sub_const s)).const_mul (-s)
    refine (this.congr_deriv (by push_cast; ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun x => ?_)
    simp only [gam, Pi.mul_apply]; ring
  have hgn := gam_ne hs h hq
  have := hd.div (hg.pow n) (pow_ne_zero n hgn)
  refine this.congr_deriv ?_
  have e : (n:ℝ) * gam s η ^ (n - 1)
        * (-s * (-(av s η) / (k s * η) * (η ^ 2 - s) + av s η * (2 * η)))
      = gam s η ^ n * ((n:ℝ) * ((-s * (-(av s η) / (k s * η) * (η ^ 2 - s) + av s η * (2 * η)))
          / gam s η)) := by
    rcases n with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; push_cast; field_simp; ring
  have hpw : (gam s ^ n) η = gam s η ^ n := rfl
  simp only [hpw]
  rw [e]
  unfold ev
  rw [hrec, pow_succ (gam s η) n]
  have hq' := pow_ne_zero n hgn
  generalize gam s η ^ n = q at hq' ⊢
  have h1 := (av_pos (s := s) h).ne'
  have h2 : η ^ 2 - s ≠ 0 := fun e => hq (by linarith)
  have h3 := h.ne'
  have h4 : 1 + s ≠ 0 := by linarith
  have h5 := hs.ne'
  unfold RR' gam k
  field_simp
  ring

/-! ## Positive sums, closed under `-d/dR` -/

omit hs in
/-- finite sums of positive multiples of `a^p (1-y)^(-m) R^(-r)`, `y` being `yf` -/
inductive Pos (s : ℝ) (b yf : ℝ → ℝ) : (ℝ → ℝ) → Prop
  | term (C q : ℝ) (m r : ℕ) (hC : 0 < C) (hq : 0 < q) :
      Pos s b yf fun η => C * b η ^ q * ((1 - yf η)⁻¹) ^ m * ((RR s η)⁻¹) ^ r
  | add {f g : ℝ → ℝ} : Pos s b yf f → Pos s b yf g → Pos s b yf fun η => f η + g η

omit hs in
theorem Pos.value {b yf : ℝ → ℝ} {J : Set ℝ} (hb : ∀ η ∈ J, 0 < b η) (hy : ∀ η ∈ J, yf η < 1)
    (hR : ∀ η ∈ J, 0 < RR s η) {f : ℝ → ℝ} (hf : Pos s b yf f) : ∀ η ∈ J, 0 < f η := by
  induction hf with
  | term C q m r hC hq =>
    intro η hη
    have h1 := Real.rpow_pos_of_pos (hb η hη) q
    have h2 : 0 < (1 - yf η)⁻¹ := inv_pos.2 (by linarith [hy η hη])
    have h3 := inv_pos.2 (hR η hη)
    positivity
  | add _ _ ih1 ih2 => exact fun η hη => add_pos (ih1 η hη) (ih2 η hη)

/-- the generic step: `-d/dR` of one term -/
theorem term_deriv {b yf : ℝ → ℝ} {η κ κ' : ℝ} (hb0 : 0 < b η) (hy : yf η < 1)
    (hb : HasDerivAt b (κ * b η / (k s * η)) η) (hdy : HasDerivAt yf (κ' * yf η / η) η)
    (h : 0 < η) (C q : ℝ) (m r : ℕ) :
    HasDerivAt (fun η => C * b η ^ q * ((1 - yf η)⁻¹) ^ m * ((RR s η)⁻¹) ^ r)
      (C * b η ^ q * ((1 - yf η)⁻¹) ^ m * ((RR s η)⁻¹) ^ r *
        (q * κ / (k s * η) + m * (κ' * yf η / η) * (1 - yf η)⁻¹ - r * RR' s η * (RR s η)⁻¹)) η := by
  have hR := (RR_pos hs h).ne'
  have h1y : 1 - yf η ≠ 0 := by intro e; linarith
  have d1 : HasDerivAt (fun η => b η ^ q) (b η ^ q * (q * κ / (k s * η))) η := by
    refine (hb.rpow_const (p := q) (Or.inl hb0.ne')).congr_deriv ?_
    rw [Real.rpow_sub_one hb0.ne']
    have := hb0.ne'
    have := (k_pos hs).ne'
    have := h.ne'
    field_simp
  have d2 : HasDerivAt (fun η => ((1 - yf η)⁻¹) ^ m)
      (((1 - yf η)⁻¹) ^ m * (m * (κ' * yf η / η) * (1 - yf η)⁻¹)) η := by
    refine (((hdy.const_sub 1).inv h1y).pow m).congr_deriv ?_
    have e : (-(-(κ' * yf η / η)) / (1 - yf η) ^ 2)
        = (1 - yf η)⁻¹ * ((κ' * yf η / η) * (1 - yf η)⁻¹) := by
      field_simp
    rw [e]
    rcases m with _ | j
    · simp
    · simp only [Pi.inv_apply, Nat.add_sub_cancel, pow_succ]; push_cast; ring
  have d3 : HasDerivAt (fun η => ((RR s η)⁻¹) ^ r)
      (((RR s η)⁻¹) ^ r * (-(r * RR' s η * (RR s η)⁻¹))) η := by
    refine (((hasDerivAt_RR hs h).inv hR).pow r).congr_deriv ?_
    have e : -RR' s η / RR s η ^ 2 = (RR s η)⁻¹ * (-(RR' s η) * (RR s η)⁻¹) := by
      field_simp
    rw [e]
    rcases r with _ | j
    · simp
    · simp only [Pi.inv_apply, Nat.add_sub_cancel, pow_succ]; push_cast; ring
  refine (((d1.const_mul C).mul d2).mul d3).congr_deriv ?_
  simp only [Pi.mul_apply]
  ring

omit hs in
/-- closure of the positive sums under `-d/dR` follows from the case of one term -/
theorem Pos.closed {b yf : ℝ → ℝ} {J : Set ℝ}
    (hterm : ∀ (C q : ℝ) (m r : ℕ), 0 < C → 0 < q → ∃ G, Pos s b yf G ∧ ∀ η ∈ J,
      HasDerivAt (fun η => C * b η ^ q * ((1 - yf η)⁻¹) ^ m * ((RR s η)⁻¹) ^ r)
        (-(RR' s η) * G η) η)
    {f : ℝ → ℝ} (hf : Pos s b yf f) :
    ∃ G, Pos s b yf G ∧ ∀ η ∈ J, HasDerivAt f (-(RR' s η) * G η) η := by
  induction hf with
  | term C q m r hC hq => exact hterm C q m r hC hq
  | add _ _ ih1 ih2 =>
    obtain ⟨G1, h1, d1⟩ := ih1
    obtain ⟨G2, h2, d2⟩ := ih2
    exact ⟨_, h1.add h2, fun η hη => ((d1 η hη).add (d2 η hη)).congr_deriv (by ring)⟩

/-! ### The region `η > √s` -/

noncomputable def yA (s η : ℝ) : ℝ := s / η ^ 2
def JA (s : ℝ) : Set ℝ := {η | 0 < η ∧ s < η ^ 2}

omit hs in
theorem av_rpow {η : ℝ} (h : 0 < η) (x : ℝ) : av s η ^ x = η ^ (-(k s)⁻¹ * x) := by
  unfold av u
  rw [← Real.rpow_mul h.le]

theorem av_sq {η : ℝ} (h : 0 < η) : av s η ^ (s + 1) = (η ^ 2)⁻¹ := by
  rw [av_rpow h]
  have : -(k s)⁻¹ * (s + 1) = -2 := by
    have : 1 + s ≠ 0 := by linarith
    unfold k; field_simp; ring
  rw [this, Real.rpow_neg h.le, Real.rpow_two]

theorem closedA {f : ℝ → ℝ} (hf : Pos s (av s) (yA s) f) :
    ∃ G, Pos s (av s) (yA s) G ∧ ∀ η ∈ JA s, HasDerivAt f (-(RR' s η) * G η) η := by
  refine Pos.closed (fun C q m r hC hq => ?_) hf
  -- the three terms of the derivative
  set T : ℝ → ℝ → ℕ → ℕ → (ℝ → ℝ) := fun C q m r η =>
    C * av s η ^ q * ((1 - yA s η)⁻¹) ^ m * ((RR s η)⁻¹) ^ r with hT
  have P1 : Pos s (av s) (yA s) (T (C * q / s) (q + s) (m + 1) r) :=
    Pos.term _ _ _ _ (by positivity) (by linarith)
  have P3 : ∀ j : ℕ, r = j + 1 → Pos s (av s) (yA s) (T (C * r) q m (r + 1)) := fun j hj =>
    Pos.term _ _ _ _ (mul_pos hC (by rw [hj]; positivity)) hq
  have P2 : ∀ j : ℕ, m = j + 1 →
      Pos s (av s) (yA s) (T (C * m * (1 + s)) (q + 2 * s + 1) (m + 2) r) := fun j hj =>
    Pos.term _ _ _ _ (by
      have : (0:ℝ) < m := by rw [hj]; positivity
      have : (0:ℝ) < 1 + s := by linarith
      positivity) (by linarith)
  set G : ℝ → ℝ := fun η => T (C * q / s) (q + s) (m + 1) r η
    + (if m = 0 then 0 else T (C * m * (1 + s)) (q + 2 * s + 1) (m + 2) r η)
    + (if r = 0 then 0 else T (C * r) q m (r + 1) η) with hG
  refine ⟨G, ?_, fun η hη => ?_⟩
  · have A1 : Pos s (av s) (yA s) (fun η => T (C * q / s) (q + s) (m + 1) r η
        + (if m = 0 then 0 else T (C * m * (1 + s)) (q + 2 * s + 1) (m + 2) r η)) := by
      by_cases hm : m = 0
      · simpa only [hm, ↓reduceIte, add_zero] using (hm ▸ P1)
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simpa only [if_neg hm] using P1.add (P2 j hj)
    by_cases hr : r = 0
    · simpa only [hG, hr, ↓reduceIte, add_zero] using (hr ▸ A1)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr
      simpa only [hG, if_neg hr] using A1.add (P3 j hj)
  obtain ⟨h0, h1⟩ := hη
  have hη2 : 0 < η ^ 2 := by positivity
  have hy : yA s η < 1 := by unfold yA; rw [div_lt_one hη2]; exact h1
  have hb0 := av_pos (s := s) h0
  have hb : HasDerivAt (av s) ((-1) * av s η / (k s * η)) η := by
    rw [neg_one_mul]; exact hasDerivAt_av hs h0
  have hdy : HasDerivAt (yA s) ((-2) * yA s η / η) η := by
    have := (hasDerivAt_const η s).div (hasDerivAt_pow 2 η) hη2.ne'
    refine this.congr_deriv ?_
    have := h0.ne'
    unfold yA; push_cast; field_simp; ring
  refine (term_deriv hs hb0 hy hb hdy h0 C q m r).congr_deriv ?_
  have hR := (RR_pos hs h0).ne'
  have h1y : (1:ℝ) - yA s η ≠ 0 := by intro e; linarith
  have e1 : av s η ^ (q + s) = av s η ^ q * (av s η ^ s) := Real.rpow_add hb0 _ _
  have e2 : av s η ^ (q + 2 * s + 1) = av s η ^ q * (av s η ^ s) * (η ^ 2)⁻¹ := by
    rw [show q + 2 * s + 1 = q + s + (s + 1) by ring, Real.rpow_add hb0, Real.rpow_add hb0,
      av_sq hs h0]
  have e3 : av s η ^ s = (av s η)⁻¹ * (η ^ 2)⁻¹ := by
    rw [← av_sq hs h0, Real.rpow_add hb0, Real.rpow_one]
    field_simp
  have key : T (C * q / s) (q + s) (m + 1) r η
      + (if m = 0 then 0 else T (C * m * (1 + s)) (q + 2 * s + 1) (m + 2) r η)
      + (if r = 0 then 0 else T (C * r) q m (r + 1) η)
      = T (C * q / s) (q + s) (m + 1) r η + T (C * m * (1 + s)) (q + 2 * s + 1) (m + 2) r η
        + T (C * r) q m (r + 1) η := by
    congr 1
    · congr 1
      split_ifs with h
      · simp [hT, h]
      · rfl
    · split_ifs with h
      · simp [hT, h]
      · rfl
  rw [hG]
  dsimp only
  rw [key, hT]
  dsimp only
  rw [e2, e1, e3]
  have hη0 := h0.ne'
  have hav := hb0.ne'
  have hs0 := hs.ne'
  have h1s : 1 + s ≠ 0 := by linarith
  have h2s : η ^ 2 - s ≠ 0 := by intro e; linarith
  generalize av s η ^ q = Aq
  unfold RR' k
  simp only [pow_succ]
  generalize ((RR s η)⁻¹) ^ r = Z
  generalize (RR s η)⁻¹ = z
  have hy1 : (1 - yA s η)⁻¹ = η ^ 2 / (η ^ 2 - s) := by
    unfold yA; rw [one_sub_div hη2.ne', inv_div]
  rw [hy1]
  generalize (η ^ 2 / (η ^ 2 - s)) ^ m = Y
  unfold yA
  field_simp
  ring

/-! ### The region `η < √s` -/

noncomputable def cv (s η : ℝ) : ℝ := av s η ^ (-s)
noncomputable def yB (s η : ℝ) : ℝ := η ^ 2 / s
def JB (s : ℝ) : Set ℝ := {η | 0 < η ∧ η ^ 2 < s}

omit hs in
theorem cv_pos {η : ℝ} (h : 0 < η) : 0 < cv s η := Real.rpow_pos_of_pos (av_pos h) _

theorem cv_inv {η : ℝ} (h : 0 < η) : cv s η ^ (1 / s) = (av s η)⁻¹ := by
  unfold cv
  rw [← Real.rpow_mul (av_pos h).le, show -s * (1 / s) = -1 by field_simp [hs.ne'],
    Real.rpow_neg_one]

theorem cv_sq {η : ℝ} (h : 0 < η) : cv s η ^ (1 + 1 / s) = η ^ 2 := by
  unfold cv
  rw [← Real.rpow_mul (av_pos h).le, show -s * (1 + 1 / s) = -(s + 1) by field_simp [hs.ne'],
    Real.rpow_neg (av_pos h).le, av_sq hs h, inv_inv]

theorem closedB {f : ℝ → ℝ} (hf : Pos s (cv s) (yB s) f) :
    ∃ G, Pos s (cv s) (yB s) G ∧ ∀ η ∈ JB s, HasDerivAt f (-(RR' s η) * G η) η := by
  refine Pos.closed (fun C q m r hC hq => ?_) hf
  set T : ℝ → ℝ → ℕ → ℕ → (ℝ → ℝ) := fun C q m r η =>
    C * cv s η ^ q * ((1 - yB s η)⁻¹) ^ m * ((RR s η)⁻¹) ^ r with hT
  have hsinv : (0:ℝ) < 1 / s := by positivity
  have P1 : Pos s (cv s) (yB s) (T (C * q / s) (q + 1 / s) (m + 1) r) :=
    Pos.term _ _ _ _ (by positivity) (by linarith)
  have P3 : ∀ j : ℕ, r = j + 1 → Pos s (cv s) (yB s) (T (C * r) q m (r + 1)) := fun j hj =>
    Pos.term _ _ _ _ (mul_pos hC (by rw [hj]; positivity)) hq
  have P2 : ∀ j : ℕ, m = j + 1 →
      Pos s (cv s) (yB s) (T (C * m * (1 + s) / s ^ 3) (q + 1 / s + (1 + 1 / s)) (m + 2) r) :=
    fun j hj => Pos.term _ _ _ _ (by
      have : (0:ℝ) < m := by rw [hj]; positivity
      have : (0:ℝ) < 1 + s := by linarith
      positivity) (by linarith)
  set G : ℝ → ℝ := fun η => T (C * q / s) (q + 1 / s) (m + 1) r η
    + (if m = 0 then 0 else T (C * m * (1 + s) / s ^ 3) (q + 1 / s + (1 + 1 / s)) (m + 2) r η)
    + (if r = 0 then 0 else T (C * r) q m (r + 1) η) with hG
  refine ⟨G, ?_, fun η hη => ?_⟩
  · have A1 : Pos s (cv s) (yB s) (fun η => T (C * q / s) (q + 1 / s) (m + 1) r η
        + (if m = 0 then 0 else
          T (C * m * (1 + s) / s ^ 3) (q + 1 / s + (1 + 1 / s)) (m + 2) r η)) := by
      by_cases hm : m = 0
      · simpa only [hm, ↓reduceIte, add_zero] using (hm ▸ P1)
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hm
        simpa only [if_neg hm] using P1.add (P2 j hj)
    by_cases hr : r = 0
    · simpa only [hG, hr, ↓reduceIte, add_zero] using (hr ▸ A1)
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hr
      simpa only [hG, if_neg hr] using A1.add (P3 j hj)
  obtain ⟨h0, h1⟩ := hη
  have hη2 : 0 < η ^ 2 := by positivity
  have hy : yB s η < 1 := by unfold yB; rw [div_lt_one hs]; exact h1
  have hav := av_pos (s := s) h0
  have hb0 := cv_pos (s := s) h0
  have hb : HasDerivAt (cv s) (s * cv s η / (k s * η)) η := by
    have := (hasDerivAt_av hs h0).rpow_const (p := -s) (Or.inl hav.ne')
    refine this.congr_deriv ?_
    rw [Real.rpow_sub_one hav.ne']
    unfold cv
    have := hav.ne'
    have := (k_pos hs).ne'
    have := h0.ne'
    field_simp
  have hdy : HasDerivAt (yB s) (2 * yB s η / η) η := by
    have := (hasDerivAt_pow 2 η).div_const s
    refine this.congr_deriv ?_
    have := h0.ne'
    have := hs.ne'
    unfold yB; push_cast; field_simp
  refine (term_deriv hs hb0 hy hb hdy h0 C q m r).congr_deriv ?_
  have hR := (RR_pos hs h0).ne'
  have h1y : (1:ℝ) - yB s η ≠ 0 := by intro e; linarith
  have e1 : cv s η ^ (q + 1 / s) = cv s η ^ q * (av s η)⁻¹ := by
    rw [Real.rpow_add hb0, cv_inv hs h0]
  have e2 : cv s η ^ (q + 1 / s + (1 + 1 / s)) = cv s η ^ q * (av s η)⁻¹ * η ^ 2 := by
    rw [Real.rpow_add hb0, e1, cv_sq hs h0]
  have key : T (C * q / s) (q + 1 / s) (m + 1) r η
      + (if m = 0 then 0 else T (C * m * (1 + s) / s ^ 3) (q + 1 / s + (1 + 1 / s)) (m + 2) r η)
      + (if r = 0 then 0 else T (C * r) q m (r + 1) η)
      = T (C * q / s) (q + 1 / s) (m + 1) r η
        + T (C * m * (1 + s) / s ^ 3) (q + 1 / s + (1 + 1 / s)) (m + 2) r η
        + T (C * r) q m (r + 1) η := by
    congr 1
    · congr 1
      split_ifs with h
      · simp [hT, h]
      · rfl
    · split_ifs with h
      · simp [hT, h]
      · rfl
  rw [hG]
  dsimp only
  rw [key, hT]
  dsimp only
  rw [e2, e1]
  have hη0 := h0.ne'
  have hav0 := hav.ne'
  have hs0 := hs.ne'
  have h1s : 1 + s ≠ 0 := by linarith
  have h2s : s - η ^ 2 ≠ 0 := by intro e; linarith
  generalize cv s η ^ q = Aq
  unfold RR' k
  simp only [pow_succ]
  generalize ((RR s η)⁻¹) ^ r = Z
  generalize (RR s η)⁻¹ = z
  have hy1 : (1 - yB s η)⁻¹ = s / (s - η ^ 2) := by
    unfold yB; rw [one_sub_div hs0, inv_div]
  rw [hy1]
  generalize (s / (s - η ^ 2)) ^ m = Y
  unfold yB
  field_simp
  ring

/-! ## The sign of `e_n` -/

theorem isOpen_JA : IsOpen (JA s) := by
  have h1 : IsOpen {η : ℝ | 0 < η} := isOpen_Ioi
  have h2 : IsOpen {η : ℝ | s < η ^ 2} := isOpen_Ioi.preimage (continuous_pow 2)
  exact h1.inter h2

theorem isOpen_JB : IsOpen (JB s) := by
  have h1 : IsOpen {η : ℝ | 0 < η} := isOpen_Ioi
  have h2 : IsOpen {η : ℝ | η ^ 2 < s} := isOpen_Iio.preimage (continuous_pow 2)
  exact h1.inter h2

omit hs in
theorem p_zero (hs : 0 < s) (η : ℝ) : p s 0 η = s / (s ^ 2 + η ^ 2) := by
  have h : s ^ 2 + η ^ 2 ≠ 0 := by positivity
  unfold p Hc
  rw [if_pos rfl, inv_re, normSq_apply]
  simp
  ring

theorem ev_zero {η : ℝ} (h : 0 < η) : ev s 0 η = s * av s η / RR s η := by
  unfold ev RR
  rw [pow_zero, div_one, p_zero hs]
  have := (av_pos (s := s) h).ne'
  have : s ^ 2 + η ^ 2 ≠ 0 := by positivity
  field_simp

theorem signA : ∀ n, ∃ G, Pos s (av s) (yA s) G ∧ ∀ η ∈ JA s, ev s n η = (-1) ^ n * G η := by
  intro n
  induction n with
  | zero =>
    refine ⟨_, Pos.term s 1 0 1 hs one_pos, fun η hη => ?_⟩
    rw [ev_zero hs hη.1]
    simp [div_eq_mul_inv]
  | succ n ih =>
    obtain ⟨G, hG, e⟩ := ih
    obtain ⟨G', hG', d⟩ := closedA hs hG
    refine ⟨G', hG', fun η hη => ?_⟩
    have hq : s - η ^ 2 ≠ 0 := by have := hη.2; intro h; linarith
    have h1 := hasDerivAt_ev hs n hη.1 hq
    have h2 : HasDerivAt (ev s n) ((-1) ^ n * (-(RR' s η) * G' η)) η := by
      refine ((d η hη).const_mul ((-1) ^ n)).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_JA hs).mem_nhds hη] with x hx using e x hx
    have h3 := h1.unique h2
    have hR := RR'_ne hs hη.1 hq
    refine mul_left_cancel₀ hR ?_
    rw [h3, pow_succ]; ring

theorem signB : ∀ n, 1 ≤ n → ∃ G, Pos s (cv s) (yB s) G ∧
    ∀ η ∈ JB s, ev s n η = (-1) ^ (n + 1) * (G η / s) := by
  -- `e₀ = 1/s - (1/s) c/R`
  have hf : Pos s (cv s) (yB s) (fun η => 1 * cv s η ^ (1:ℝ) * ((1 - yB s η)⁻¹) ^ 0
      * ((RR s η)⁻¹) ^ 1) := Pos.term 1 1 0 1 one_pos one_pos
  have e0 : ∀ η ∈ JB s, ev s 0 η = 1 / s - (1 * cv s η ^ (1:ℝ) * ((1 - yB s η)⁻¹) ^ 0
      * ((RR s η)⁻¹) ^ 1) / s := by
    intro η hη
    have h0 := hη.1
    have hav := av_pos (s := s) h0
    have hc : cv s η = RR s η - s ^ 2 * av s η := by
      have : cv s η = av s η * η ^ 2 := by
        unfold cv
        have h2 : av s η ^ (-s) = av s η ^ (1:ℝ) * (av s η ^ (s + 1))⁻¹ := by
          rw [← Real.rpow_neg hav.le, ← Real.rpow_add hav]; congr 1; ring
        rw [h2, Real.rpow_one, av_sq hs h0, inv_inv]
      rw [this]; unfold RR; ring
    rw [ev_zero hs h0]
    have hR := (RR_pos hs h0).ne'
    have hs0 := hs.ne'
    simp only [Real.rpow_one, one_mul, pow_zero, mul_one, pow_one]
    rw [hc]
    field_simp
    ring
  have step : ∀ (n : ℕ) (G : ℝ → ℝ), Pos s (cv s) (yB s) G → ∀ (c d : ℝ),
      (∀ η ∈ JB s, ev s n η = c + d * G η) → ∃ G', Pos s (cv s) (yB s) G' ∧
        ∀ η ∈ JB s, ev s (n + 1) η = -d * G' η := by
    intro n G hG c d e
    obtain ⟨G', hG', der⟩ := closedB hs hG
    refine ⟨G', hG', fun η hη => ?_⟩
    have hq : s - η ^ 2 ≠ 0 := by have := hη.2; intro h; linarith
    have h1 := hasDerivAt_ev hs n hη.1 hq
    have h2 : HasDerivAt (ev s n) (d * (-(RR' s η) * G' η)) η := by
      refine (((der η hη).const_mul d).const_add c).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_JB hs).mem_nhds hη] with x hx using e x hx
    have h3 := h1.unique h2
    have hR := RR'_ne hs hη.1 hq
    refine mul_left_cancel₀ hR ?_
    rw [h3]; ring
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    obtain ⟨G', hG', h⟩ := step 0 _ hf (1 / s) (-(1 / s)) fun η hη => by rw [e0 η hη]; ring
    exact ⟨G', hG', fun η hη => by rw [h η hη]; ring⟩
  | succ n hn ih =>
    obtain ⟨G, hG, e⟩ := ih
    obtain ⟨G', hG', h⟩ := step n G hG 0 ((-1) ^ (n + 1) / s) fun η hη => by rw [e η hη]; ring
    exact ⟨G', hG', fun η hη => by rw [h η hη]; ring⟩

/-! ## Step 4 -/

/-- `Q_n(iη) = h_n(iη) (s - η²)^(n-1)` -/
noncomputable def Q (s : ℝ) (n : ℕ) (η : ℝ) : ℂ :=
  I * η * (NC s n).eval (I * η) / (I * η + s) ^ (n + 1)

theorem p_eq_Q {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (hq : s - η ^ 2 ≠ 0) :
    (Q s n η).re = (s - η ^ 2) ^ (n - 1) * p s n η := by
  unfold p Hc Q
  rw [if_neg (by omega), sq_add_eq]
  have h1 := I_mul_add_ne hs η
  have h2 : (((s - η ^ 2 : ℝ)) : ℂ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hq)
  rw [← re_ofReal_mul]
  congr 1
  push_cast at h2 ⊢
  field_simp

theorem Q_pos_off {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (h0 : 0 < η) (hq : s - η ^ 2 ≠ 0) :
    0 < (-1) ^ (n - 1) * (Q s n η).re := by
  have hgam := gam_ne hs h0 hq
  have hp : p s n η = gam s η ^ n * ev s n η := by
    unfold ev
    rw [mul_div_cancel₀ _ (pow_ne_zero n hgam)]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [p_eq_Q hs hn hq, hp, Nat.add_sub_cancel, ← mul_assoc, ← mul_assoc, ← mul_pow]
  have hav := av_pos (s := s) h0
  rcases lt_or_gt_of_ne hq with h | h
  · have hη : η ∈ JA s := ⟨h0, by linarith⟩
    obtain ⟨G, hG, e⟩ := signA hs (m + 1)
    have hGp : 0 < G η := Pos.value (J := JA s) (fun x hx => av_pos hx.1)
      (fun x hx => by
        unfold yA
        rw [div_lt_one (pow_pos hx.1 2)]; exact hx.2)
      (fun x hx => RR_pos hs hx.1) hG η hη
    have hg : gam s η < 0 := by
      unfold gam
      have : 0 < s * av s η * (η ^ 2 - s) := mul_pos (mul_pos hs hav) (by linarith)
      linarith
    rw [e η hη]
    have key : (-1 * (s - η ^ 2)) ^ m * gam s η ^ (m + 1) * ((-1) ^ (m + 1) * G η)
        = (η ^ 2 - s) ^ m * (-gam s η) ^ (m + 1) * G η := by
      rw [neg_pow (gam s η)]; ring
    rw [key]
    exact mul_pos (mul_pos (pow_pos (by linarith) _) (pow_pos (by linarith) _)) hGp
  · have hη : η ∈ JB s := ⟨h0, by linarith⟩
    obtain ⟨G, hG, e⟩ := signB hs (m + 1) hn
    have hGp : 0 < G η := Pos.value (J := JB s) (fun x hx => cv_pos hx.1)
      (fun x hx => by unfold yB; rw [div_lt_one hs]; exact hx.2)
      (fun x hx => RR_pos hs hx.1) hG η hη
    have hg : 0 < gam s η := by
      unfold gam
      have : 0 < s * av s η * (s - η ^ 2) := mul_pos (mul_pos hs hav) h
      nlinarith
    rw [e η hη]
    have key : (-1 * (s - η ^ 2)) ^ m * gam s η ^ (m + 1) * ((-1) ^ (m + 1 + 1) * (G η / s))
        = (s - η ^ 2) ^ m * gam s η ^ (m + 1) * (G η / s) := by
      have h1 : ((-1:ℝ)) ^ m * (-1) ^ (m + 1 + 1) = 1 := by
        rw [← pow_add, show m + (m + 1 + 1) = 2 * (m + 1) by ring, pow_mul]; simp
      rw [mul_pow (-1 : ℝ)]
      linear_combination ((s - η ^ 2) ^ m * gam s η ^ (m + 1) * (G η / s)) * h1
    rw [key]
    exact mul_pos (mul_pos (pow_pos h _) (pow_pos hg _)) (div_pos hGp hs)

theorem Q_pos_at : ∀ n, 1 ≤ n → 0 < (-1) ^ (n - 1) * (Q s n (Real.sqrt s)).re := by
  set t := Real.sqrt s with ht
  have ht0 : 0 < t := Real.sqrt_pos.2 hs
  have htt : t ^ 2 = s := Real.sq_sqrt hs.le
  have hw : (I * t) ^ 2 + s = 0 := by
    rw [sq_add_eq, htt]; simp
  have h1 := I_mul_add_ne hs t
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    have e : Q s 1 t = I * t * (((1:ℂ) + s) / 2) / (I * t + s) ^ 2 := by
      simp [Q, NC, N]
    have e2 : (Q s 1 t).re = 2 * k s * s ^ 2 / normSq ((I * t + s) ^ 2) := by
      rw [e, div_re]
      have a : (I * t * (((1:ℂ) + s) / 2)) = ⟨0, t * ((1 + s) / 2)⟩ := by
        apply Complex.ext <;> simp
      have b : (I * t + s) ^ 2 = ⟨s ^ 2 - t ^ 2, 2 * s * t⟩ := by
        rw [sq]; apply Complex.ext <;> simp <;> ring
      rw [a, b]
      simp only [zero_mul, zero_div, zero_add]
      congr 1
      unfold k
      linear_combination (s * (1 + s)) * htt
    have hn0 : 0 < normSq ((I * t + s) ^ 2) := normSq_pos.2 (pow_ne_zero _ h1)
    rw [e2]
    have := k_pos hs
    simp only [Nat.sub_self, pow_zero, one_mul]
    positivity
  | succ n hn ih =>
    have e : Q s (n + 1) t = ((-(s * (1 + s) * (2 * n - 1)) : ℝ) : ℂ) * Q s n t := by
      unfold Q
      rw [NC_succ hn, hw]
      have hsq : (I * t) ^ 2 = -(s:ℂ) := by linear_combination hw
      rw [hsq, show n + 1 + 1 = (n + 1) + 1 from rfl, pow_succ (I * t + s) (n + 1)]
      push_cast
      field_simp
      ring
    rw [e, re_ofReal_mul, Nat.add_sub_cancel]
    have hc : 0 < s * (1 + s) * (2 * (n:ℝ) - 1) := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      have : (0:ℝ) < 2 * n - 1 := by linarith
      have : (0:ℝ) < 1 + s := by linarith
      positivity
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [Nat.add_sub_cancel] at ih
    rw [pow_succ]
    have := mul_pos hc ih
    nlinarith [this]

/-- **Step 4** -/
theorem Q_pos {n : ℕ} (hn : 1 ≤ n) {η : ℝ} (h0 : 0 < η) : 0 < (-1) ^ (n - 1) * (Q s n η).re := by
  by_cases hq : s - η ^ 2 = 0
  · have : η = Real.sqrt s := by
      rw [show s = η ^ 2 by linarith, Real.sqrt_sq h0.le]
    rw [this]
    exact Q_pos_at hs n hn
  · exact Q_pos_off hs hn h0 hq

end TypeB
