import SquareCover.Sound.AffBoxR
import SquareCover.Sound.AffBoxS

/-! A kernel theorem `Aff.run … = true` gives the mass bound on its whole box. -/

namespace SquareCover.Sound

open MeasureTheory Set Real Aff

theorem runR_good {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hW : 0 < W) (hT : PackAff T M W lim l)
    {f x y w v ta tb c : ℕ} {k : ℕ → Bool} (h1 : w ≤ x) (h2 : v ≤ y) (h3 : ta < tb) (e1 : x + w ≤ 2097152) (e2 : y + v ≤ 2097152)
    (e4 : tb ≤ 442368) (p : (ta + tb) % 2 = 0) (e3 : 65536 ≤ ta) (h : Aff.run (Aff.boxR T) f x y w v ta tb c k = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → GoodW M W lim X Y τ :=
  (lemma6_aff (Aff.boxR T) _ _ _ _ _ tb (fun _ _ _ _ _ _ a1 a2 a3 b1 b2 b3 q c1 _ hb =>
    boxR_sound hW hT a1 a2 b1 b2 c1 b3 a3.le q hb) f x y w v ta tb c k h1 h2 h3 e1 e2 e4 p e3 (Nat.le_add_left _ _) h).1

theorem runS_good {T : Aff.Tab} {M : ℕ → GM} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} (hW : 0 < W) (hT : PackAff T M W lim l) (kx ky : Bool)
    {f x y w v ta tb c : ℕ} {k : ℕ → Bool} (h1 : w ≤ x) (h2 : v ≤ y) (h3 : ta < tb) (e1 : x + w ≤ cond kx 9437184 4194304)
    (e2 : y + v ≤ cond ky 9437184 4194304) (e4 : tb ≤ 65536) (p : (ta + tb) % 2 = 0)
    (h : Aff.run (Aff.boxS T kx ky) f x y w v ta tb c k = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → Far kx X τ → Far ky Y τ → GoodW M W lim (scaled kx X τ) (scaled ky Y τ) τ :=
  (lemma6_aff (Aff.boxS T kx ky) (fun X Y τ => Far kx X τ → Far ky Y τ → GoodW M W lim (scaled kx X τ) (scaled ky Y τ) τ)
    _ _ _ 0 tb (fun _ _ _ _ _ _ a1 a2 a3 b1 b2 b3 q _ _ hb =>
    boxS_sound hW hT kx ky a1 a2 b1 b2 b3 a3.le q (by omega) hb) f x y w v ta tb c k h1 h2 h3 e1 e2 e4 p (Nat.zero_le _) (Nat.le_add_left _ _) h).1

end SquareCover.Sound
