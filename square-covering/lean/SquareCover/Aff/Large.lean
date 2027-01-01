import SquareCover.Aff.CornerRoots
import SquareCover.Aff.SideRoots

/-! **S(k² + 3) = k for every k ≥ 10.** -/
namespace SquareCover

/-- `k² + 3` unit squares do not cover a square of side `> k`, for `k ≥ 10`. -/
theorem no_cover_ge_10 (k : ℕ) (hk : 10 ≤ k) {L : ℝ} (hL : (k : ℝ) < L) : ¬ Covers (k ^ 2 + 3) (box L) :=
  Sound.no_cover_large Sound.CornerG.roots Sound.SideG.roots k hk hL

end SquareCover
