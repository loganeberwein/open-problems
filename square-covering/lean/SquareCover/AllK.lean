/-
  `S(k² + 2) = k` for every `k ≥ 3`, from the parts proved so far.

  * `k = 3, 4, 5, 6`: unconditional point certificates (`Grid12.K3.S11`, …, `Grid12.K6.S38`).
  * `k ≥ 7`: the measure `Layer.layer k` (`Layer.S_layer`), **conditional** on
    `Layer.SideInequality k` and `Layer.CornerInequality k`, which are not yet proved in Lean.
-/
import SquareCover.Grid12
import SquareCover.Layer.Measure

namespace SquareCover

theorem S_sq_add_two_of_inequalities (k : ℕ) (hk : 3 ≤ k)
    (h1 : 7 ≤ k → Layer.SideInequality k) (h2 : 7 ≤ k → Layer.CornerInequality k) :
    IsGreatest {L : ℝ | Covers (k ^ 2 + 2) (box L)} k := by
  rcases Nat.lt_or_ge k 7 with h | h
  · interval_cases k
    · simpa using Grid12.K3.S11
    · simpa using Grid12.K4.S18
    · simpa using Grid12.K5.S27
    · simpa using Grid12.K6.S38
  · exact Layer.S_layer k (by omega) (h1 h) (h2 h)

end SquareCover
