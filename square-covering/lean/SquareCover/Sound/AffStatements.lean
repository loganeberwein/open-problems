import SquareCover.Sound.Block
import SquareCover.Sound.Cones
import SquareCover.Sound.AffForms

/-! Statements for `k ≥ 10` (Sections H and T) in final form.  Each `sorry` is one work item. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-- Densities (times `W`) on the quarter grid of the plane: `rho a b` on the cell `[a/4,(a+1)/4] × [b/4,(b+1)/4]`,
`V a b` on piece `b` of the line `x = a/4`, `H a b` on piece `b` of the line `y = a/4`. -/
structure Model where
  rho : ℤ → ℤ → ℕ
  V : ℤ → ℤ → ℕ
  H : ℤ → ℤ → ℕ

noncomputable def cellSet (a b : ℤ) : Set (ℝ × ℝ) := Icc ((a : ℝ) / 4) ((a + 1 : ℝ) / 4) ×ˢ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)

noncomputable def Model.measure (M : Model) (W : ℕ) : Measure (ℝ × ℝ) :=
  Measure.sum fun p : ℤ × ℤ => ((M.rho p.1 p.2 : ENNReal) / W) • volume.restrict (cellSet p.1 p.2)
    + ((M.V p.1 p.2 : ENNReal) / W) • Measure.map (fun y => ((p.1 : ℝ) / 4, y)) (volume.restrict (Icc ((p.2 : ℝ) / 4) ((p.2 + 1 : ℝ) / 4)))
    + ((M.H p.1 p.2 : ENNReal) / W) • Measure.map (fun x => (x, (p.1 : ℝ) / 4)) (volume.restrict (Icc ((p.2 : ℝ) / 4) ((p.2 + 1 : ℝ) / 4)))

/-- The model seen after a quarter turn of the window `[-3/4, 23/4]²`: `(x, y) ↦ (y, 5 - x)`. -/
def Model.turn (M : Model) : Model where
  rho a b := M.rho b (19 - a)
  V a b := M.H (20 - a) b
  H a b := M.V a (19 - b)

/-- Digit of the entry `(a, b)` in block `r`. -/
def idx (r a b : ℕ) : ℕ := (r * 36 + a) * 40 + b

/-- The packed tables belong to the model and its three quarter turns (`decide`).  `l r gx gy` is the reference
density `λ` of a translate, `lim = ⌊ε W 2^24⌋`. -/
structure PackAff (T : Aff.Tab) (M : Model) (W lim : ℕ) (l : ℕ → ℕ → ℕ → ℕ) : Prop where
  wv : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.WV (idx r a b) = (Model.turn^[r] M).V (a - 6) (b - 7)
  cv : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.CV (idx r a b) = 4194304 * ∑ j ∈ Finset.range b, (Model.turn^[r] M).V (a - 6) (j - 7)
  wh : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.WH (idx r a b) = (Model.turn^[r] M).H (b - 6) (a - 7)
  ch : ∀ r < 4, ∀ a < 36, ∀ b < 40, dig T.CH (idx r a b) = 4194304 * ∑ j ∈ Finset.range a, (Model.turn^[r] M).H (b - 6) (j - 7)
  guard : ∀ i, dig T.G i = if i < 5760 then 2 ^ 47 else 0
  limit : ∀ r < 4, ∀ gx < 26, ∀ gy < 26, l r gx gy ≤ W ∧ dig T.L (idx r gx gy) = 2 ^ 47 + lim + (W - l r gx gy) * 2 ^ 24
  limit' : ∀ i, 2 ^ 47 ≤ dig T.L i ∨ 5760 ≤ i
  shape : T.cells.length = 7 ∧ ∀ row ∈ T.cells, row.length = 7
  cells : ∀ j i : Fin 7, ∀ r < 4, ∀ gx < 26, ∀ gy < 26,
    (dig ((T.cells.getD j []).getD i (0, 0)).1 (idx r gx gy) : ℤ) - dig ((T.cells.getD j []).getD i (0, 0)).2 (idx r gx gy)
      = (Model.turn^[r] M).rho (gx - 3 + (i - 3 : ℤ)) (gy - 3 + (j - 3 : ℤ)) - l r gx gy
  small : ∀ i, dig T.WV i < 2 ^ 14 ∧ dig T.WH i < 2 ^ 14 ∧ dig T.CV i < 2 ^ 41 ∧ dig T.CH i < 2 ^ 41 ∧
    ∀ row ∈ T.cells, ∀ c ∈ row, dig c.1 i < 2 ^ 15 ∧ dig c.2 i < 2 ^ 15 ∧ (dig c.1 i = 0 ∨ dig c.2 i = 0)

/-- Bound for all centres in the cells `-3, …, 22` of the model and its turns. -/
def GoodAff (M : Model) (W : ℕ) (ε : ENNReal) (X Y τ : ℝ) : Prop :=
  ∀ r < 4, ∀ g h : ℤ, -3 ≤ g → g ≤ 22 → -3 ≤ h → h ≤ 22 →
    (Model.turn^[r] M).measure W (openSq 1 ((g : ℝ) / 4 + X / 2 ^ 24, (h : ℝ) / 4 + Y / 2 ^ 24)
      (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤ 1 + ε

/-- Offsets for which the small-tilt leaf is right without the near-line coordinate: distance `≥ (9/16) sin θ`. -/
def Far (near : Bool) (x τ : ℝ) : Prop :=
  near = true ∨ (9437184 * sin (ang (τ / 2 ^ 20)) ≤ x ∧ x ≤ 2 ^ 22 - 9437184 * sin (ang (τ / 2 ^ 20)))

/-- **Leaf of the second-order check, tilts ≥ 1/16** (Lemmas 1, 2, 4, 5, H1–H5). -/
theorem boxR_sound {T : Aff.Tab} {M : Model} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} {ε : NNReal} (hW : 0 < W ∧ W ≤ 10000)
    (hT : PackAff T M W lim l) (hlim : (lim : ℝ) ≤ ε * W * 2 ^ 24) {x y w v ta tb : ℕ} (h1 : w ≤ x) (h2 : v ≤ y)
    (e1 : x + w ≤ 2097152) (e2 : y + v ≤ 2097152) (e3 : 65536 ≤ ta) (e4 : tb ≤ 442368) (h3 : ta ≤ tb) (h4 : tb ≤ ta + 8192)
    (h5 : (ta + tb) % 2 = 0) (h : Aff.boxR T x y w v ta tb = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → GoodAff M W ε X Y τ := by
  sorry

/-- **Leaf of the second-order check, tilts ≤ 1/16.** -/
theorem boxS_sound {T : Aff.Tab} {M : Model} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} {ε : NNReal} (hW : 0 < W ∧ W ≤ 10000)
    (hT : PackAff T M W lim l) (hlim : (lim : ℝ) ≤ ε * W * 2 ^ 24) (kx ky : Bool) {x y w v ta tb : ℕ} (h1 : w ≤ x) (h2 : v ≤ y)
    (e1 : x + w ≤ cond kx 9437184 4194304) (e2 : y + v ≤ cond ky 9437184 4194304) (e4 : tb ≤ 65536) (h3 : ta ≤ tb)
    (h4 : tb ≤ ta + 8192) (h5 : (ta + tb) % 2 = 0) (h6 : 0 < tb) (h : Aff.boxS T kx ky x y w v ta tb = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → Far kx X τ → Far ky Y τ →
      GoodAff M W ε (scaled kx X τ) (scaled ky Y τ) τ := by
  sorry

/-- A kernel theorem `Aff.run (boxR T) … = true` gives the bound on its whole box. -/
theorem runR_good {T : Aff.Tab} {M : Model} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} {ε : NNReal} (hW : 0 < W ∧ W ≤ 10000)
    (hT : PackAff T M W lim l) (hlim : (lim : ℝ) ≤ ε * W * 2 ^ 24) {f x y w v ta tb c : ℕ} {k : ℕ → Bool} (h1 : w ≤ x) (h2 : v ≤ y)
    (h3 : ta < tb) (e1 : x + w ≤ 2097152) (e2 : y + v ≤ 2097152) (e4 : tb ≤ 442368) (p : (ta + tb) % 2 = 0) (e3 : 65536 ≤ ta)
    (h4 : tb ≤ ta + 8192) (h : Aff.run (Aff.boxR T) f x y w v ta tb c k = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → GoodAff M W ε X Y τ :=
  (lemma6_aff (Aff.boxR T) _ _ _ _ _ _ (fun _ _ _ _ _ _ a1 a2 a3 b1 b2 b3 q c1 c2 hb =>
    boxR_sound hW hT hlim a1 a2 b1 b2 c1 b3 a3.le c2 q hb) f x y w v ta tb c k h1 h2 h3 e1 e2 e4 p e3 h4 h).1

/-- The same for `boxS`. -/
theorem runS_good {T : Aff.Tab} {M : Model} {W lim : ℕ} {l : ℕ → ℕ → ℕ → ℕ} {ε : NNReal} (hW : 0 < W ∧ W ≤ 10000)
    (hT : PackAff T M W lim l) (hlim : (lim : ℝ) ≤ ε * W * 2 ^ 24) (kx ky : Bool) {f x y w v ta tb c : ℕ} {k : ℕ → Bool}
    (h1 : w ≤ x) (h2 : v ≤ y) (h3 : ta < tb) (e1 : x + w ≤ cond kx 9437184 4194304) (e2 : y + v ≤ cond ky 9437184 4194304)
    (e4 : tb ≤ 65536) (p : (ta + tb) % 2 = 0) (h4 : tb ≤ ta + 8192) (h : Aff.run (Aff.boxS T kx ky) f x y w v ta tb c k = true) :
    ∀ X Y τ : ℝ, In x w X → In y v Y → τ ∈ Icc (ta : ℝ) tb → Far kx X τ → Far ky Y τ →
      GoodAff M W ε (scaled kx X τ) (scaled ky Y τ) τ :=
  (lemma6_aff (Aff.boxS T kx ky) (fun X Y τ => Far kx X τ → Far ky Y τ → GoodAff M W ε (scaled kx X τ) (scaled ky Y τ) τ)
    _ _ _ 0 _ (fun _ _ _ _ _ _ a1 a2 a3 b1 b2 b3 q _ c2 hb =>
    boxS_sound hW hT hlim kx ky a1 a2 b1 b2 b3 a3.le c2 q (by omega) hb) f x y w v ta tb c k h1 h2 h3 e1 e2 e4 p (Nat.zero_le _) h4 h).1

/-! ### Tiny tilts on a side -/

/-- The half-plane model: vertical lines at integers with density `lam j` at height `[j/4,(j+1)/4]`, horizontal lines
`y = j/4` with density `bn j` within `1/4` of the integers and `bf j` elsewhere, area density `al j`, and `W` from `H/4` up. -/
def sideModel (W H : ℕ) (lam al bn bf : ℕ → ℕ) : Model where
  rho _ b := if b < 0 then 0 else if b < H then al b.toNat else W
  V a b := if a % 4 = 0 ∧ 0 ≤ b ∧ b < H then lam b.toNat else 0
  H a b := if 0 ≤ a ∧ a < H then (if b % 4 = 0 ∨ b % 4 = 3 then bn a.toNat else bf a.toNat) else 0

/-- **Lemma T (tiny tilts).** Follows from `Aff.Tiny.list_nonpos`, which is proved. -/
theorem side_tiny (lam al bn bf : ℕ → ℕ)
    (hlam : List.map lam (List.range 12) = [4167, 3972, 3375, 2600, 5368, 2718, 2361, 1365, 2787, 2718, 2032, 0])
    (hal : List.map al (List.range 12) = [528, 528, 528, 528, 528, 528, 4122, 4122, 4122, 4122, 4321, 8486])
    (hbn : List.map bn (List.range 12) = [3656, 0, 0, 0, 1834, 0, 0, 0, 0, 0, 0, 0])
    (hbf : List.map bf (List.range 12) = [4171, 1773, 1751, 536, 2821, 1828, 1684, 1277, 1665, 1604, 1682, 755])
    {t : ℝ} (h0 : 0 < t) (h1 : t ≤ 1 / 64) (z : ℝ × ℝ) :
    (sideModel 10000 12 lam al bn bf).measure 10000 (openSq 1 z (cos (ang t)) (sin (ang t))) ≤ 1 := by
  sorry

/-- **Goal for `k ≥ 10`.** From `boxR_sound`, `boxS_sound` (corner with `ε = 269/100000`, side with `ε = 0`, tilts `≥ 1/64`),
`side_tiny`, and `C3.tolerant_principle` with `m = 124`; the measure is glued from the side and corner models as in Section F. -/
theorem cover_bound_large (k : ℕ) (hk : 10 ≤ k) {L : ℝ} (hL : (k : ℝ) < L) : ¬ Covers (k ^ 2 + 3) (SquareCover.box L) := by
  sorry

end SquareCover.Sound
