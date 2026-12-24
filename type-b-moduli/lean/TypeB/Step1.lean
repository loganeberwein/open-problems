import TypeB.Basic

/-!
# Step 1: `B_n(-s) = 2^n (1+s) h_n(1)`

`u = w^(-1/k)`, `Xf` is the new variable `z` and `g` the integrating factor. A *tower* is a
sequence of functions with `p_n' = X' p_{n+1}`, that is, the successive derivatives in `z`.
-/

namespace TypeB

open Polynomial Finset Set

variable (s : ℝ)

noncomputable def k : ℝ := (1 + s) / 2
noncomputable def u (w : ℝ) : ℝ := w ^ (-(k s)⁻¹)
noncomputable def Xf (w : ℝ) : ℝ := (s ^ 2 * (u s w - 1) - u s w * w ^ 2 + 1) / (s * (1 + s))
noncomputable def g (w : ℝ) : ℝ := u s w * (w ^ 2 + s) / (1 + s)
/-- `X'` -/
noncomputable def cc (w : ℝ) : ℝ := -g s w / (k s * w)

noncomputable def H (n : ℕ) (w : ℝ) : ℝ :=
  if n = 0 then (w + s)⁻¹
  else w * (N s n).eval w / ((w + s) ^ (n + 1) * (w ^ 2 + s) ^ (n - 1))

noncomputable def F (n : ℕ) (w : ℝ) : ℝ := H s n w / g s w ^ n

variable {s} (hs : 0 < s)
include hs

theorem k_pos : 0 < k s := by unfold k; linarith

omit hs in
theorem u_pos {w : ℝ} (hw : 0 < w) : 0 < u s w := Real.rpow_pos_of_pos hw _

theorem g_pos {w : ℝ} (hw : 0 < w) : 0 < g s w := by
  have := u_pos (s := s) hw
  unfold g
  have : 0 < w ^ 2 + s := by positivity
  positivity

theorem cc_neg {w : ℝ} (hw : 0 < w) : cc s w < 0 := by
  unfold cc
  have := g_pos hs hw
  have := k_pos hs
  exact div_neg_of_neg_of_pos (by linarith) (by positivity)

omit hs in
theorem u_one : u s 1 = 1 := Real.one_rpow _

theorem g_one : g s 1 = 1 := by
  unfold g
  rw [u_one]
  have : 1 + s ≠ 0 := by linarith
  field_simp

theorem hasDerivAt_u {w : ℝ} (hw : 0 < w) :
    HasDerivAt (u s) (-(u s w) / (k s * w)) w := by
  have h := Real.hasDerivAt_rpow_const (x := w) (p := -(k s)⁻¹) (Or.inl hw.ne')
  refine h.congr_deriv ?_
  rw [Real.rpow_sub_one hw.ne']
  unfold u
  have := (k_pos hs).ne'
  have := hw.ne'
  field_simp

theorem hasDerivAt_Xf {w : ℝ} (hw : 0 < w) : HasDerivAt (Xf s) (cc s w) w := by
  have hu := hasDerivAt_u hs hw
  have h := ((((hu.sub_const 1).const_mul (s ^ 2)).sub (hu.mul (hasDerivAt_pow 2 w))).add_const
    1).div_const (s * (1 + s))
  refine h.congr_deriv ?_
  have h1 : s ≠ 0 := hs.ne'
  have h2 : 1 + s ≠ 0 := by linarith
  have h3 := hw.ne'
  unfold cc g k
  push_cast
  field_simp
  ring

theorem hasDerivAt_g {w : ℝ} (hw : 0 < w) :
    HasDerivAt (g s) (g s w * (s * (w ^ 2 - 1) / (k s * w * (w ^ 2 + s)))) w := by
  have h := ((hasDerivAt_u hs hw).mul ((hasDerivAt_pow 2 w).add_const s)).div_const (1 + s)
  refine h.congr_deriv ?_
  have h2 : 1 + s ≠ 0 := by linarith
  have h3 := hw.ne'
  have h4 : w ^ 2 + s ≠ 0 := by positivity
  unfold g k
  push_cast
  field_simp
  ring

/-- the recursion `h_{n+1} = n s (w²-1)/(w²+s) h_n - k w h_n'` -/
theorem H_rec (n : ℕ) {w : ℝ} (hw : 0 < w) : ∃ d, HasDerivAt (H s n) d w ∧
    H s (n + 1) w = (n:ℝ) * s * (w ^ 2 - 1) / (w ^ 2 + s) * H s n w - k s * w * d := by
  have h1 : w + s ≠ 0 := by positivity
  have h2 : w ^ 2 + s ≠ 0 := by positivity
  have h3 := hw.ne'
  rcases n with _ | m
  · have e0 : H s 0 = fun w => (w + s)⁻¹ := by funext x; simp [H]
    refine ⟨-1 / (w + s) ^ 2, ?_, ?_⟩
    · rw [e0]
      exact ((hasDerivAt_id w).add_const s).inv h1
    · rw [e0]
      simp only [H, Nat.zero_add, one_ne_zero, ↓reduceIte, N, eval_C, Nat.sub_self, pow_zero,
        mul_one, Nat.cast_zero, zero_mul, zero_div, zero_sub]
      unfold k
      field_simp
  · set P := N s (m + 1) with hP
    have e1 : H s (m + 1) = fun w => w * P.eval w / ((w + s) ^ (m + 2) * (w ^ 2 + s) ^ m) := by
      funext x; simp [H, hP]
    have dden : HasDerivAt (fun w => (w + s) ^ (m + 2) * (w ^ 2 + s) ^ m)
        ((w + s) ^ (m + 2) * (w ^ 2 + s) ^ m *
          (((m:ℝ) + 2) / (w + s) + 2 * (m:ℝ) * w / (w ^ 2 + s))) w := by
      have a := ((hasDerivAt_id w).add_const s).pow (m + 2)
      have b := ((hasDerivAt_pow 2 w).add_const s).pow m
      refine (a.mul b).congr_deriv ?_
      have eb : (m:ℝ) * (w ^ 2 + s) ^ (m - 1) * ((2:ℕ) * w ^ (2 - 1))
          = (w ^ 2 + s) ^ m * (2 * (m:ℝ) * w / (w ^ 2 + s)) := by
        rcases m with _ | j
        · simp
        · rw [Nat.add_sub_cancel, pow_succ]
          push_cast
          field_simp
          exact (pow_succ' _ _).symm
      have ea : ((m + 2 : ℕ) : ℝ) * (id w + s) ^ (m + 2 - 1) * 1
          = (w + s) ^ (m + 2) * (((m:ℝ) + 2) / (w + s)) := by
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
    have e2 : H s (m + 1 + 1) w
        = w * (step s (m + 1) P).eval w / ((w + s) ^ (m + 3) * (w ^ 2 + s) ^ (m + 1)) := by
      rw [hP, ← N_succ s (by omega : 1 ≤ m + 1)]
      simp [H]
    rw [e2, e1]
    simp only [id_eq, Pi.mul_apply]
    have e3 : (w + s) ^ (m + 3) = (w + s) ^ (m + 2) * (w + s) := pow_succ _ _
    have e4 : (w ^ 2 + s) ^ (m + 1) = (w ^ 2 + s) ^ m * (w ^ 2 + s) := pow_succ _ _
    rw [e3, e4]
    have ha := pow_ne_zero (m + 2) h1
    have hb := pow_ne_zero m h2
    generalize (w + s) ^ (m + 2) = α at ha ⊢
    generalize (w ^ 2 + s) ^ m = β at hb ⊢
    simp only [step, eval_add, eval_mul, eval_sub, eval_C, eval_X, eval_pow, eval_one, k]
    push_cast
    field_simp
    ring

/-! ## Towers -/

omit hs in
def Tower (c : ℝ → ℝ) (p : ℕ → ℝ → ℝ) : Prop :=
  ∀ n, ∀ w, 0 < w → HasDerivAt (p n) (c w * p (n + 1) w) w

theorem F_tower : Tower (cc s) (F s) := by
  intro n w hw
  obtain ⟨d, hd, hrec⟩ := H_rec hs n hw
  have hg := (g_pos hs hw).ne'
  have h := hd.div ((hasDerivAt_g hs hw).pow n) (pow_ne_zero n hg)
  refine h.congr_deriv ?_
  have h2 : w ^ 2 + s ≠ 0 := by positivity
  have h3 := hw.ne'
  have h4 := (k_pos hs).ne'
  have e : (n:ℝ) * g s w ^ (n - 1) *
        (g s w * (s * (w ^ 2 - 1) / (k s * w * (w ^ 2 + s))))
      = g s w ^ n * ((n:ℝ) * (s * (w ^ 2 - 1) / (k s * w * (w ^ 2 + s)))) := by
    rcases n with _ | j
    · simp
    · rw [Nat.add_sub_cancel, pow_succ]; push_cast; ring
  simp only [Pi.pow_apply]
  rw [e]
  unfold F cc
  rw [hrec, pow_succ]
  have hq := pow_ne_zero n hg
  have hq' : (g s ^ n) w = g s w ^ n := rfl
  try rw [hq']
  field_simp
  ring

omit hs in
theorem Tower.mul {c : ℝ → ℝ} {p q : ℕ → ℝ → ℝ} (hp : Tower c p) (hq : Tower c q) :
    Tower c fun n w => ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (p i w * q (n - i) w) := by
  intro n w hw
  have h : HasDerivAt (fun w => ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (p i w * q (n - i) w))
      (∑ i ∈ range (n + 1), (n.choose i : ℝ) *
        (c w * p (i + 1) w * q (n - i) w + p i w * (c w * q (n - i + 1) w))) w :=
    HasDerivAt.fun_sum fun i _ => ((hp i w hw).mul (hq (n - i) w hw)).const_mul _
  refine h.congr_deriv ?_
  dsimp only
  rw [sum_choose_succ_mul (fun i j => p i w * q j w) n, mul_add, mul_sum, mul_sum,
    ← sum_add_distrib]
  refine sum_congr rfl fun i hi => ?_
  have : n - i + 1 = n + 1 - i := by have := mem_range.1 hi; omega
  rw [this]
  ring

theorem Tower.unique {p q : ℕ → ℝ → ℝ} (hp : Tower (cc s) p) (hq : Tower (cc s) q)
    (h0 : ∀ w, 0 < w → p 0 w = q 0 w) : ∀ n w, 0 < w → p n w = q n w := by
  intro n
  induction n with
  | zero => exact h0
  | succ n ih =>
    intro w hw
    have e : p n =ᶠ[nhds w] q n := by
      filter_upwards [Ioi_mem_nhds hw] with x hx using ih x hx
    have := (hp n w hw).unique ((hq n w hw).congr_of_eventuallyEq e)
    exact mul_left_cancel₀ (cc_neg hs hw).ne this

/-! ## The tower of `u` -/

omit hs in
noncomputable def a (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => u s
  | n + 1 => fun w => deriv (a s n) w / cc s w

omit hs in
theorem contDiffOn_u : ContDiffOn ℝ (⊤ : ℕ∞) (u s) (Ioi 0) :=
  contDiffOn_id.rpow_const_of_ne fun _ hx => (mem_Ioi.1 hx).ne'

theorem contDiffOn_cc : ContDiffOn ℝ (⊤ : ℕ∞) (cc s) (Ioi 0) := by
  have hk := (k_pos hs).ne'
  unfold cc g
  refine ContDiffOn.div ?_ (contDiffOn_const.mul contDiffOn_id) fun x hx =>
    mul_ne_zero hk (mem_Ioi.1 hx).ne'
  exact ((contDiffOn_u.mul ((contDiffOn_id.pow 2).add contDiffOn_const)).div_const _).neg

theorem contDiffOn_a : ∀ n, ContDiffOn ℝ (⊤ : ℕ∞) (a s n) (Ioi 0)
  | 0 => contDiffOn_u
  | n + 1 => by
    refine ContDiffOn.div ?_ (contDiffOn_cc hs) fun x hx => (cc_neg hs hx).ne
    exact (contDiffOn_a n).deriv_of_isOpen isOpen_Ioi (by norm_cast)

theorem a_tower : Tower (cc s) (a s) := by
  intro n w hw
  have h : DifferentiableAt ℝ (a s n) w :=
    ((contDiffOn_a hs n).differentiableOn (by simp)).differentiableAt (Ioi_mem_nhds hw)
  refine h.hasDerivAt.congr_deriv ?_
  rw [a, mul_div_cancel₀ _ (cc_neg hs hw).ne]

theorem a_one {w : ℝ} (hw : 0 < w) : a s 1 w = (1 + s) / (w ^ 2 + s) := by
  show deriv (u s) w / cc s w = _
  rw [(hasDerivAt_u hs hw).deriv]
  have := (u_pos (s := s) hw).ne'
  have h2 : w ^ 2 + s ≠ 0 := by positivity
  have h3 := hw.ne'
  have h4 := (k_pos hs).ne'
  have h5 : 1 + s ≠ 0 := by linarith
  unfold cc g
  field_simp

/-- the tower of `E = 1 + x + x z - x A` at `x = -s` -/
noncomputable def ee (s : ℝ) : ℕ → ℝ → ℝ
  | 0 => fun w => 1 - s - s * Xf s w + s * a s 0 w
  | 1 => fun w => -s + s * a s 1 w
  | n + 2 => fun w => s * a s (n + 2) w

theorem ee_tower : Tower (cc s) (ee s) := by
  intro n w hw
  have h := a_tower hs
  match n with
  | 0 =>
    have := (((hasDerivAt_Xf hs hw).const_mul s).const_sub (1 - s)).add ((h 0 w hw).const_mul s)
    exact this.congr_deriv (by simp [ee]; ring)
  | 1 =>
    have := ((h 1 w hw).const_mul s).const_add (-s)
    exact this.congr_deriv (by simp [ee]; ring)
  | m + 2 =>
    have := (h (m + 2) w hw).const_mul s
    exact this.congr_deriv (by simp [ee]; ring)

theorem ee_zero {w : ℝ} : ee s 0 w = g s w := by
  have h1 : s ≠ 0 := hs.ne'
  have h2 : 1 + s ≠ 0 := by linarith
  show 1 - s - s * Xf s w + s * u s w = g s w
  unfold Xf g
  field_simp
  ring

theorem first_identity (n : ℕ) {w : ℝ} (hw : 0 < w) :
    ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (ee s i w * a s (n - i + 1) w) = a s n w := by
  have hshift : Tower (cc s) fun n => a s (n + 1) := fun n => a_tower hs (n + 1)
  refine Tower.unique hs ((ee_tower hs).mul hshift) (a_tower hs) (fun w hw => ?_) n w hw
  simp only [zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
    Nat.sub_self]
  rw [ee_zero hs, a_one hs hw]
  show g s w * ((1 + s) / (w ^ 2 + s)) = u s w
  have h2 : w ^ 2 + s ≠ 0 := by positivity
  have h5 : 1 + s ≠ 0 := by linarith
  unfold g
  field_simp

omit hs in
noncomputable def b (s : ℝ) (n : ℕ) (w : ℝ) : ℝ := (1 + s) * F s n w

theorem b_tower : Tower (cc s) (b s) := fun n w hw =>
  ((F_tower hs n w hw).const_mul (1 + s)).congr_deriv (by simp [b]; ring)

theorem second_identity (n : ℕ) {w : ℝ} (hw : 0 < w) :
    2 * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (ee s i w * b s (n - i + 1) w)
      = (1 + s) * b s n w
        - s * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (b s i w * b s (n - i) w) := by
  have hshift : Tower (cc s) fun n => b s (n + 1) := fun n => b_tower hs (n + 1)
  have hL := (ee_tower hs).mul hshift
  have hBB := (b_tower hs).mul (b_tower hs)
  refine Tower.unique hs
    (p := fun n w => 2 * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (ee s i w * b s (n - i + 1) w))
    (q := fun n w => (1 + s) * b s n w
      - s * ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (b s i w * b s (n - i) w))
    (fun n w hw => ?_) (fun n w hw => ?_) (fun w hw => ?_) n w hw
  · exact ((hL n w hw).const_mul 2).congr_deriv (by ring)
  · exact (((b_tower hs n w hw).const_mul (1 + s)).sub ((hBB n w hw).const_mul s)).congr_deriv
      (by ring)
  · simp only [zero_add, range_one, sum_singleton, Nat.choose_self, Nat.cast_one, one_mul,
      Nat.sub_self]
    rw [ee_zero hs]
    have h1 : w + s ≠ 0 := by positivity
    have hg := (g_pos hs hw).ne'
    have h3 : H s 1 w = w * ((1 + s) / 2) / (w + s) ^ 2 := by simp [H, N]
    have h0 : H s 0 w = (w + s)⁻¹ := by simp [H]
    simp only [b, F, h3, h0, pow_zero, div_one, pow_one]
    field_simp
    ring

/-! ## The coefficients at `w = 1` -/

theorem a_eval : ∀ n, a s n 1 = (A n).eval (-s) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have h0 : a s 0 1 = 1 := u_one
    have h1 : a s 1 1 = 1 := by
      rw [a_one hs one_pos]
      have : 1 + s ≠ 0 := by linarith
      field_simp
    match n with
    | 0 => rw [h0, A_zero, eval_one]
    | 1 => rw [h1, A_one, eval_one]
    | m + 2 =>
      set n := m + 1 with hn
      have h := first_identity hs n one_pos
      have e2 : ∀ i ∈ Finset.Ico 2 (n + 1), (n.choose i : ℝ) * (ee s i 1 * a s (n - i + 1) 1)
          = s * ((n.choose i : ℝ) * (A i).eval (-s) * (A (n + 1 - i)).eval (-s)) := by
        intro i hi
        rw [Finset.mem_Ico] at hi
        obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
        rw [show ee s (j + 2) 1 = s * a s (j + 2) 1 from rfl, ih (j + 2) (by omega),
          ih (n - (j + 2) + 1) (by omega), show n - (j + 2) + 1 = n + 1 - (j + 2) by omega]
        ring
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega), sum_eq_sum_Ico_succ_bot (by omega),
        sum_congr rfl e2, ← mul_sum] at h
      have z0 : ee s 0 1 = 1 := by rw [ee_zero hs, g_one hs]
      have z1 : ee s 1 1 = 0 := by
        show -s + s * a s 1 1 = 0
        rw [h1]; ring
      rw [z0, z1] at h
      simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, zero_mul, mul_zero,
        zero_add] at h
      have e : m + 2 = n + 1 := by omega
      rw [e, A_succ (by omega : 1 ≤ n), eval_add, eval_mul, eval_X, eval_finsetSum]
      simp only [eval_mul, eval_C]
      rw [← ih n (by omega)]
      linarith

/-- **Step 1** -/
theorem B_eval (n : ℕ) : (B n).eval (-s) = 2 ^ n * (1 + s) * H s n 1 := by
  have key : ∀ n, (B n).eval (-s) = 2 ^ n * b s n 1 := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have b0 : b s 0 1 = 1 := by
        have : 1 + s ≠ 0 := by linarith
        have h : H s 0 1 = (1 + s)⁻¹ := by simp [H]
        simp only [b, F, h, pow_zero, div_one]
        field_simp
      match n with
      | 0 => rw [b0, B_zero]; simp
      | n + 1 =>
        have h := second_identity hs n one_pos
        have hb : ∀ m, m < n + 1 → b s m 1 = (B m).eval (-s) / 2 ^ m := fun m hm => by
          rw [ih m hm]; field_simp
        have z0 : ee s 0 1 = 1 := by rw [ee_zero hs, g_one hs]
        have z1 : ee s 1 1 = 0 := by
          show -s + s * a s 1 1 = 0
          rw [a_eval hs, A_one, eval_one]; ring
        -- the left side
        have hL : ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (ee s i 1 * b s (n - i + 1) 1)
            = b s (n + 1) 1 + s * ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) *
                ((A i).eval (-s) * ((B (n + 1 - i)).eval (-s) / 2 ^ (n + 1 - i))) := by
          have hsub : range (n + 1) = insert 0 (insert 1 (Finset.Icc 2 n)) ∨ n = 0 := by
            rcases Nat.eq_zero_or_pos n with h | h
            · exact Or.inr h
            left
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rcases hsub with hsub | h0
          swap
          · subst h0; simp [z0]
          rw [hsub, sum_insert (by simp), sum_insert (by simp), z0, z1, mul_sum]
          simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, zero_mul,
            mul_zero, zero_add]
          congr 1
          refine sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          obtain ⟨j, rfl⟩ : ∃ j, i = j + 2 := ⟨i - 2, by omega⟩
          rw [show ee s (j + 2) 1 = s * a s (j + 2) 1 from rfl, a_eval hs,
            show n - (j + 2) + 1 = n + 1 - (j + 2) by omega, hb _ (by omega)]
          ring
        -- the right side
        have hR : ∑ i ∈ range (n + 1), (n.choose i : ℝ) * (b s i 1 * b s (n - i) 1)
            = b s n 1 + (∑ i ∈ Finset.Icc 1 n, (n.choose i : ℝ) *
                ((B i).eval (-s) * (B (n - i)).eval (-s))) / 2 ^ n := by
          have hsub : range (n + 1) = insert 0 (Finset.Icc 1 n) := by
            ext i
            simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
            omega
          rw [hsub, sum_insert (by simp), sum_div]
          simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul, b0]
          congr 1
          refine sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          rw [hb i (by omega), hb (n - i) (by omega)]
          have : (2:ℝ) ^ n = 2 ^ i * 2 ^ (n - i) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          field_simp
        have hsum : ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) *
              ((A i).eval (-s) * ((B (n + 1 - i)).eval (-s) / 2 ^ (n + 1 - i)))
            = (∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) * 2 ^ i *
              (A i).eval (-s) * (B (n + 1 - i)).eval (-s)) / 2 ^ (n + 1) := by
          rw [sum_div]
          refine sum_congr rfl fun i hi => ?_
          rw [Finset.mem_Icc] at hi
          have : (2:ℝ) ^ (n + 1) = 2 ^ i * 2 ^ (n + 1 - i) := by
            rw [← pow_add]; congr 1; omega
          rw [this]
          field_simp
        rw [hL, hR, hsum, hb n (by omega)] at h
        rw [B_succ, eval_add, eval_add, eval_mul, eval_mul, eval_X, eval_finsetSum,
          eval_finsetSum]
        simp only [eval_mul, eval_C]
        have e1 : ∑ i ∈ Finset.Icc 1 n, (n.choose i : ℝ) * (B i).eval (-s) * (B (n - i)).eval (-s)
            = ∑ i ∈ Finset.Icc 1 n, (n.choose i : ℝ) *
                ((B i).eval (-s) * (B (n - i)).eval (-s)) :=
          sum_congr rfl fun i _ => by ring
        rw [e1]
        generalize ∑ i ∈ Finset.Icc 1 n, (n.choose i : ℝ) *
                ((B i).eval (-s) * (B (n - i)).eval (-s)) = S1 at h ⊢
        generalize ∑ i ∈ Finset.Icc 2 n, (n.choose i : ℝ) * 2 ^ i *
              (A i).eval (-s) * (B (n + 1 - i)).eval (-s) = S2 at h ⊢
        generalize (B n).eval (-s) = β at h ⊢
        have h2 : (2:ℝ) ^ n ≠ 0 := by positivity
        rw [pow_succ] at h ⊢
        generalize (2:ℝ) ^ n = q at h h2 ⊢
        field_simp at h
        linear_combination (-1 : ℝ) * h
  rw [key n, b, F, g_one hs, one_pow, div_one]
  ring

end TypeB
