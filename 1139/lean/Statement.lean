import Erdos1139Official

/-!
# The headline statement

Read this file to see what is claimed. It uses only Mathlib notions: `Ω n` is the number of prime
factors of `n` counted with multiplicity, `Nat.nth p k` is the `k`-th (from `0`) natural number
satisfying `p`. So `u k` is the paper's `u_{k+1}`.

    lake env lean Statement.lean
-/

open Nat Filter
open scoped ArithmeticFunction.Omega Topology

namespace Statement

/-- the positive integers with at most two prime factors, in increasing order -/
noncomputable def u : ℕ → ℕ := Nat.nth (fun n ↦ 0 < n ∧ Ω n ≤ 2)

theorem erdos_1139 :
    atTop.limsup (fun k : ℕ ↦ (((u (k + 1) : ℝ) - (u k : ℝ)) / Real.log (↑k + 1) : EReal)) = ⊤ :=
  Erdos1139.erdos_1139

end Statement
