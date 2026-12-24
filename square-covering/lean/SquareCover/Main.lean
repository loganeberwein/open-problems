import SquareCover.Final

/-! # The main theorem in the form stated in the paper -/

namespace SquareCover

/-- For every `k ≥ 3` and every real `L > k`, no `k² + 1` closed unit squares (any centres and
rotations) cover the square `[0, L]²`. -/
theorem no_cover_sq_add_one (k : ℕ) (hk : 3 ≤ k) (L : ℝ) (hL : (k : ℝ) < L) :
    ¬ Covers (k * k + 1) (box L) :=
  fun h => not_le.2 hL ((square_cover_sq_add_one k hk).2 h)

end SquareCover
