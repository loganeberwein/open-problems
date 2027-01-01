import SquareCover.Sound.AffFinal
import SquareCover.Sound.AffTiny9

/-! **`S(k² + 3) = k` for `k ≥ 10`** from the root boxes that the kernel files check. -/

namespace SquareCover.Sound

theorem no_cover_large (Rc : ARoots cornerM.wins 10000 451307110 0) (Rs : ARoots sideM.wins 10000 0 2)
    (k : ℕ) (hk : 10 ≤ k) {L : ℝ} (hL : (k : ℝ) < L) : ¬ Covers (k ^ 2 + 3) (SquareCover.box L) :=
  cover_bound_large Rc Rs side_tiny k hk hL

end SquareCover.Sound
