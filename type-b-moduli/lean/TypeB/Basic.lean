import TypeB.Imports

/-!
# The polynomials

`A n` and `B n` are the two recurrences of the statement. `N s n` is the numerator of the
auxiliary rational function `h_n` at the point `x = -s`.
-/

namespace TypeB

open Polynomial Finset

/-- `A₀ = A₁ = 1`, `A_{n+1} = A_n + x Σ_{j=2}^{n} C(n,j) A_j A_{n+1-j}`. -/
noncomputable def A : ℕ → ℝ[X]
  | 0 => 1
  | 1 => 1
  | n + 2 => A (n + 1) + X * ∑ j ∈ (Ico 2 (n + 2)).attach,
      C (((n + 1).choose j.1 : ℕ) : ℝ) * A j.1 * A (n + 2 - j.1)
  termination_by n => n
  decreasing_by
    all_goals first
      | omega
      | (have := mem_Ico.1 j.2; omega)

/-- `B₀ = 1`,
`B_{n+1} = B_n + x Σ_{j=1}^{n} C(n,j) B_j B_{n-j} + x Σ_{j=2}^{n} C(n,j) 2^j A_j B_{n+1-j}`. -/
noncomputable def B : ℕ → ℝ[X]
  | 0 => 1
  | n + 1 => B n
      + X * ∑ j ∈ (Icc 1 n).attach, C ((n.choose j.1 : ℕ) : ℝ) * B j.1 * B (n - j.1)
      + X * ∑ j ∈ (Icc 2 n).attach,
          C (((n.choose j.1 : ℕ) : ℝ) * 2 ^ j.1) * A j.1 * B (n + 1 - j.1)
  termination_by n => n
  decreasing_by
    all_goals first
      | omega
      | (have := mem_Icc.1 j.2; omega)
      | (have := mem_Icc.1 j.2; simp; omega)

theorem A_zero : A 0 = 1 := by rw [A]
theorem A_one : A 1 = 1 := by rw [A]

theorem A_succ {n : ℕ} (hn : 1 ≤ n) :
    A (n + 1) = A n + X * ∑ j ∈ Ico 2 (n + 1), C ((n.choose j : ℕ) : ℝ) * A j * A (n + 1 - j) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [A, sum_attach (Ico 2 (m + 2)) fun j => C (((m + 1).choose j : ℕ) : ℝ) * A j * A (m + 2 - j)]

theorem B_zero : B 0 = 1 := by rw [B]

theorem B_succ (n : ℕ) : B (n + 1) = B n
    + X * ∑ j ∈ Icc 1 n, C ((n.choose j : ℕ) : ℝ) * B j * B (n - j)
    + X * ∑ j ∈ Icc 2 n, C (((n.choose j : ℕ) : ℝ) * 2 ^ j) * A j * B (n + 1 - j) := by
  rw [B, sum_attach (Icc 1 n) fun j => C ((n.choose j : ℕ) : ℝ) * B j * B (n - j),
    sum_attach (Icc 2 n) fun j => C (((n.choose j : ℕ) : ℝ) * 2 ^ j) * A j * B (n + 1 - j)]

theorem B_one : B 1 = 1 := by
  rw [B_succ, B_zero]; simp

theorem B_eval_zero (n : ℕ) : (B n).eval 0 = 1 := by
  induction n with
  | zero => simp [B_zero]
  | succ n ih => rw [B_succ]; simp [ih]

theorem A_natDegree : ∀ n, (A n).natDegree ≤ n - 2 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [A_zero]
    | 1 => simp [A_one]
    | m + 2 =>
      rw [A_succ (by omega : 1 ≤ m + 1)]
      refine natDegree_add_le_of_degree_le ((ih (m + 1) (by omega)).trans (by omega)) ?_
      rcases Nat.eq_zero_or_pos m with hm | hm
      · subst hm; simp
      refine natDegree_mul_le.trans ?_
      have : (∑ j ∈ Ico 2 (m + 1 + 1),
          C (((m + 1).choose j : ℕ) : ℝ) * A j * A (m + 1 + 1 - j)).natDegree ≤ m - 1 := by
        refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
        rw [mem_Ico] at hj
        refine natDegree_mul_le.trans ?_
        have h1 := (natDegree_C_mul_le (((m + 1).choose j : ℕ) : ℝ) (A j)).trans (ih j (by omega))
        have h2 := ih (m + 1 + 1 - j) (by omega)
        omega
      have := natDegree_X_le (R := ℝ)
      omega

/-- `B n` is monic of degree `n - 1` -/
theorem B_monic_natDegree : ∀ n, (B n).Monic ∧ (B n).natDegree = n - 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => simp [B_zero]
    | 1 => simp [B_one]
    | m + 2 =>
      set n := m + 1 with hn
      have hB := ih n (by omega)
      set R : ℝ[X] := B n
        + X * ∑ j ∈ Ico 1 n, C ((n.choose j : ℕ) : ℝ) * B j * B (n - j)
        + X * ∑ j ∈ Icc 2 n, C (((n.choose j : ℕ) : ℝ) * 2 ^ j) * A j * B (n + 1 - j) with hR
      have hsplit : B (n + 1) = X * B n + R := by
        rw [B_succ n, hR, ← Ico_insert_right (show 1 ≤ n by omega),
          sum_insert (by simp), Nat.choose_self, Nat.sub_self, B_zero, Nat.cast_one, map_one]
        ring
      have hRd : R.natDegree ≤ n - 1 := by
        refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le hB.2.le ?_) ?_
        · rcases Nat.eq_zero_or_pos m with h0 | h0
          · have : Ico 1 n = ∅ := by simp [hn, h0]
            simp [this]
          refine natDegree_mul_le.trans ?_
          have : (∑ j ∈ Ico 1 n, C ((n.choose j : ℕ) : ℝ) * B j * B (n - j)).natDegree
              ≤ n - 2 := by
            refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
            rw [mem_Ico] at hj
            refine natDegree_mul_le.trans ?_
            have h1 := (natDegree_C_mul_le ((n.choose j : ℕ) : ℝ) (B j)).trans
              (ih j (by omega)).2.le
            have h2 := (ih (n - j) (by omega)).2.le
            omega
          have := natDegree_X_le (R := ℝ)
          omega
        · rcases Nat.eq_zero_or_pos m with h0 | h0
          · have : Icc 2 n = ∅ := by simp [hn, h0]
            simp [this]
          refine natDegree_mul_le.trans ?_
          have : (∑ j ∈ Icc 2 n,
              C (((n.choose j : ℕ) : ℝ) * 2 ^ j) * A j * B (n + 1 - j)).natDegree ≤ n - 2 := by
            refine natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
            rw [mem_Icc] at hj
            refine natDegree_mul_le.trans ?_
            have h1 := (natDegree_C_mul_le (((n.choose j : ℕ) : ℝ) * 2 ^ j) (A j)).trans
              (A_natDegree j)
            have h2 := (ih (n + 1 - j) (by omega)).2.le
            omega
          have := natDegree_X_le (R := ℝ)
          omega
      have hXB : (X * B n).Monic := monic_X.mul hB.1
      have hXd : (X * B n).natDegree = n := by
        rw [monic_X.natDegree_mul hB.1, natDegree_X, hB.2]; omega
      have hlt : R.degree < (X * B n).degree := by
        refine degree_le_natDegree.trans_lt ?_
        rw [degree_eq_natDegree hXB.ne_zero, hXd]
        exact_mod_cast (show R.natDegree < n by omega)
      have e : m + 2 = n + 1 := by omega
      rw [e, hsplit]
      refine ⟨hXB.add_of_left hlt, ?_⟩
      rw [natDegree_add_eq_left_of_degree_lt hlt, hXd]
      omega

/-! ## The numerators of `h_n` -/

noncomputable def step (s : ℝ) (n : ℕ) (P : ℝ[X]) : ℝ[X] :=
  (X + C s) * (C ((n:ℝ) * s) * (X ^ 2 - 1) * P
      - C ((1 + s) / 2) * (X ^ 2 + C s) * (P + X * derivative P)
      + C (2 * ((1 + s) / 2) * ((n:ℝ) - 1)) * X ^ 2 * P)
    + C ((1 + s) / 2 * ((n:ℝ) + 1)) * X * (X ^ 2 + C s) * P

noncomputable def N (s : ℝ) : ℕ → ℝ[X]
  | 0 => 0
  | 1 => C ((1 + s) / 2)
  | n + 2 => step s (n + 1) (N s (n + 1))

theorem N_succ (s : ℝ) {n : ℕ} (hn : 1 ≤ n) : N s (n + 1) = step s n (N s n) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rfl

theorem step_coeff (s : ℝ) {n : ℕ} (hn : 1 ≤ n) (P : ℝ[X]) (hP : P.natDegree ≤ 3 * n - 3) :
    (step s n P).natDegree ≤ 3 * n ∧
      (step s n P).coeff (3 * n) = ((n:ℝ) * s + (1 + s) / 2) * P.coeff (3 * n - 3) := by
  set k := (1 + s) / 2 with hk
  set d := 3 * n - 3 with hd
  set D := X * derivative P with hD
  set a := (n:ℝ) * s - k + 2 * k * ((n:ℝ) - 1) with ha
  set b := -(n:ℝ) * s - k * s with hb
  set c3 : ℝ[X] := C (a + k * ((n:ℝ) + 1)) * P - C k * D with hc3
  set c2 : ℝ[X] := C s * (C a * P - C k * D) with hc2
  set c1 : ℝ[X] := C (b + k * ((n:ℝ) + 1) * s) * P - C (k * s) * D with hc1
  set c0 : ℝ[X] := C s * (C b * P - C (k * s) * D) with hc0
  have key : step s n P = X ^ 3 * c3 + X ^ 2 * c2 + X ^ 1 * c1 + c0 := by
    simp only [step, hc3, hc2, hc1, hc0, ha, hb, hD, ← hk, map_add, map_sub, map_mul, map_neg,
      map_one, map_natCast, map_ofNat]
    ring
  have hDd : D.natDegree ≤ d := by
    rcases Nat.eq_zero_or_pos P.natDegree with h | h
    · obtain ⟨c, hc⟩ := natDegree_eq_zero.1 h
      simp [hD, ← hc]
    refine natDegree_mul_le.trans ?_
    have h1 := natDegree_derivative_le P
    have h2 := natDegree_X_le (R := ℝ)
    omega
  have hcomb : ∀ u v : ℝ, (C u * P - C v * D).natDegree ≤ d := fun u v =>
    natDegree_sub_le_of_le ((natDegree_C_mul_le _ _).trans hP) ((natDegree_C_mul_le _ _).trans hDd)
      |>.trans (max_self d).le
  have h3 : c3.natDegree ≤ d := hcomb _ _
  have h2 : c2.natDegree ≤ d := (natDegree_C_mul_le _ _).trans (hcomb _ _)
  have h1 : c1.natDegree ≤ d := hcomb _ _
  have h0 : c0.natDegree ≤ d := (natDegree_C_mul_le _ _).trans (hcomb _ _)
  have hm : ∀ (i : ℕ) (c : ℝ[X]), c.natDegree ≤ d → (X ^ i * c).natDegree ≤ i + d := fun i c hc =>
    natDegree_mul_le.trans (add_le_add (natDegree_X_pow_le i) hc)
  have e3 : 3 * n = d + 3 := by omega
  constructor
  · rw [key]
    refine natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
      (natDegree_add_le_of_degree_le ((hm 3 _ h3).trans (by omega))
        ((hm 2 _ h2).trans (by omega))) ((hm 1 _ h1).trans (by omega))) (h0.trans (by omega))
  · have hDc : D.coeff d = (d:ℝ) * P.coeff d := by
      rcases Nat.eq_zero_or_pos d with h | h
      · rw [h, hD, coeff_X_mul_zero]; simp
      obtain ⟨m, hm'⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
      rw [hm', hD, coeff_X_mul, coeff_derivative]
      push_cast; ring
    have z2 : (X ^ 2 * c2).coeff (d + 3) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((hm 2 _ h2).trans_lt (by omega))
    have z1 : (X ^ 1 * c1).coeff (d + 3) = 0 :=
      coeff_eq_zero_of_natDegree_lt ((hm 1 _ h1).trans_lt (by omega))
    have z0 : c0.coeff (d + 3) = 0 := coeff_eq_zero_of_natDegree_lt (h0.trans_lt (by omega))
    rw [key, e3, coeff_add, coeff_add, coeff_add, z2, z1, z0, coeff_X_pow_mul, add_zero, add_zero,
      add_zero, hc3, coeff_sub, coeff_C_mul, coeff_C_mul, hDc]
    have hdn : (d:ℝ) = 3 * (n:ℝ) - 3 := by
      rw [hd, Nat.cast_sub (by omega)]; push_cast; ring
    rw [hdn, ha]
    ring

theorem N_degree {s : ℝ} (hs : 0 < s) : ∀ n, 1 ≤ n →
    (N s n).natDegree = 3 * n - 3 ∧ 0 < (N s n).leadingCoeff := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    refine ⟨by simp [N], ?_⟩
    rw [N, leadingCoeff_C]
    positivity
  | succ n hn ih =>
    obtain ⟨hd, hl⟩ := ih
    obtain ⟨h1, h2⟩ := step_coeff s hn (N s n) hd.le
    have hc : 0 < (N s (n + 1)).coeff (3 * n) := by
      rw [N_succ s hn, h2, ← hd]
      exact mul_pos (by positivity) hl
    have e : 3 * (n + 1) - 3 = 3 * n := by omega
    have hdeg : (N s (n + 1)).natDegree = 3 * n :=
      le_antisymm (by rw [N_succ s hn]; exact h1) (le_natDegree_of_ne_zero hc.ne')
    refine ⟨hdeg.trans e.symm, ?_⟩
    rw [leadingCoeff, hdeg]
    exact hc

theorem N_ne_zero {s : ℝ} (hs : 0 < s) {n : ℕ} (hn : 1 ≤ n) : N s n ≠ 0 :=
  leadingCoeff_ne_zero.1 (N_degree hs n hn).2.ne'

/-- `N_n(0)` has sign `(-1)^(n-1)` -/
theorem N_eval_zero {s : ℝ} (hs : 0 < s) : ∀ n, 1 ≤ n → 0 < (-1) ^ (n - 1) * (N s n).eval 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => simp [N]; linarith
  | succ n hn ih =>
    have h : (N s (n + 1)).eval 0 = -(s ^ 2 * ((n:ℝ) + (1 + s) / 2)) * (N s n).eval 0 := by
      rw [N_succ s hn]
      simp [step]
      ring
    have e : n + 1 - 1 = (n - 1) + 1 := by omega
    rw [h, e, pow_succ]
    have : 0 < s ^ 2 * ((n:ℝ) + (1 + s) / 2) := by positivity
    nlinarith [mul_pos this ih]

end TypeB
