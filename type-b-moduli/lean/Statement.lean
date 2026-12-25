import TypeB

/-!
# The headline statements, with the definitions they depend on

Read this file to see what is claimed. `A` and `B` are restated here in full (the recursions of
Ferroni-Pagaria-Vecchi), shown equal to the project's, and each theorem is closed by the theorem
of the same name in the project.

    lake env lean Statement.lean
-/

namespace Statement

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

theorem A_eq : ∀ n, A n = TypeB.A n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [A, TypeB.A_zero]
    | 1 => rw [A, TypeB.A_one]
    | m + 2 =>
      rw [A, TypeB.A_succ (by omega : 1 ≤ m + 1), ih (m + 1) (by omega),
        sum_attach (Ico 2 (m + 2)) fun j => C (((m + 1).choose j : ℕ) : ℝ) * A j * A (m + 2 - j)]
      congr 2
      refine sum_congr rfl fun j hj => ?_
      have := mem_Ico.1 hj
      rw [ih j (by omega), ih (m + 2 - j) (by omega)]

theorem B_eq : ∀ n, B n = TypeB.B n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n with
    | 0 => rw [B, TypeB.B_zero]
    | m + 1 =>
      rw [B, TypeB.B_succ, ih m (by omega),
        sum_attach (Icc 1 m) fun j => C ((m.choose j : ℕ) : ℝ) * B j * B (m - j),
        sum_attach (Icc 2 m) fun j => C (((m.choose j : ℕ) : ℝ) * 2 ^ j) * A j * B (m + 1 - j)]
      congr 2
      · congr 1
        refine sum_congr rfl fun j hj => ?_
        have := mem_Icc.1 hj
        rw [ih j (by omega), ih (m - j) (by omega)]
      · refine sum_congr rfl fun j hj => ?_
        have := mem_Icc.1 hj
        rw [A_eq, ih (m + 1 - j) (by omega)]

/-- **Conjecture 4.13**: for `n ≥ 2`, `B_n` is a product of `n - 1` factors with distinct negative
roots, and the roots of `B_n` and `B_{n+1}` strictly interlace. -/
theorem conjecture_4_13 (n : ℕ) (hn : 2 ≤ n) :
    ∃ τ : Fin (n - 1) → ℝ, StrictMono τ ∧ (∀ i, τ i < 0) ∧ B n = ∏ i, (X - C (τ i)) ∧
    ∃ σ : Fin n → ℝ, StrictMono σ ∧ (∀ i, σ i < 0) ∧ B (n + 1) = ∏ i, (X - C (σ i)) ∧
      ∀ i : Fin (n - 1), σ ⟨i.val, by omega⟩ < τ i ∧ τ i < σ ⟨i.val + 1, by omega⟩ := by
  simpa only [B_eq] using TypeB.conjecture_4_13 n hn

/-- every `B_n` is real-rooted -/
theorem B_splits (n : ℕ) : (B n).Splits := B_eq n ▸ TypeB.B_splits n

/-- ultra-log-concavity of the coefficients -/
theorem B_ultraLogConcave (n : ℕ) (hn : 2 ≤ n) :
    (∀ k ≤ n - 1, 0 < (B n).coeff k) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ n - 1 →
      ((B n).coeff (k - 1) / ((n - 1).choose (k - 1) : ℝ))
          * ((B n).coeff (k + 1) / ((n - 1).choose (k + 1) : ℝ))
        ≤ ((B n).coeff k / ((n - 1).choose k : ℝ)) ^ 2 := by
  simpa only [B_eq] using TypeB.B_ultraLogConcave n hn

end Statement
