import SquareCover.Sound.Geometry
import SquareCover.Sound.Trees
import SquareCover.C3.Principle

/-! The line measures for `k = 5, …, 9`, the facts about the tables that the kernel checks, and the mass of the box. -/

namespace SquareCover.Sound

open MeasureTheory Set Real

/-! ### The line measure for `k = 5, …, 9` -/

/-- Segment `b` (a quarter) of the vertical line `x = a/4`, as a measure. -/
noncomputable def segV (a b : ℕ) : Measure (ℝ × ℝ) :=
  Measure.map (fun y => ((a : ℝ) / 4, y)) (volume.restrict (Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)))

/-- Segment `b` of the horizontal line `y = a/4`. -/
noncomputable def segH (a b : ℕ) : Measure (ℝ × ℝ) :=
  Measure.map (fun x => (x, (a : ℝ) / 4)) (volume.restrict (Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)))

/-- `V a b / W` is the density on segment `b` of line `a`, for `a ≤ n`, `b < n`. -/
noncomputable def lineMeasure (V : ℕ → ℕ → ℕ) (n W : ℕ) : Measure (ℝ × ℝ) :=
  ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range n, ((V a b : ENNReal) / W) • (segV a b + segH a b)

/-- Facts about the table that `decide` checks. -/
structure TableOK (V : ℕ → ℕ → ℕ) (n : ℕ) : Prop where
  zero : ∀ a b, (n < a ∨ n ≤ b) → V a b = 0
  flipLine : ∀ a ≤ n, ∀ b, V (n - a) b = V a b
  flipPos : ∀ a, ∀ b < n, V a (n - 1 - b) = V a b

/-- The packed numbers contain the table of `V` in the block that starts at line `β` (`N` digits in all);
`ι(a,b) = (β + a) 56 + b` with `a, b` shifted by 8.  Checked by `decide`. -/
structure PackOK (T : Lines.Tab) (V : ℕ → ℕ → ℕ) (n β N lim : ℕ) : Prop where
  room : (β + n + 17) * 56 ≤ N ∧ n ≤ 36
  guard : ∀ i, dig T.G i = if i < N then 2 ^ 47 else 0
  limit : ∀ a < n + 17, ∀ b < 56, dig T.L ((β + a) * 56 + b) = 2 ^ 47 + lim
  limit' : ∀ i, ∃ l ≤ 2 ^ 46, dig T.L i = if i < N then 2 ^ 47 + l else 0
  bound : ∀ i, dig T.CV i ≤ 2 ^ 40 ∧ dig T.CH i ≤ 2 ^ 40 ∧ dig T.WV i < 2 ^ 15 ∧ dig T.WH i < 2 ^ 15
  empty : ∀ i, N ≤ i → dig T.CV i = 0 ∧ dig T.CH i = 0 ∧ dig T.WV i = 0 ∧ dig T.WH i = 0
  wv : ∀ a < n + 17, ∀ b < 56, dig T.WV ((β + a) * 56 + b) = if 8 ≤ a ∧ 8 ≤ b then V (a - 8) (b - 8) else 0
  cv : ∀ a < n + 17, ∀ b < 56, dig T.CV ((β + a) * 56 + b) =
    if 8 ≤ a then 4194304 * ∑ j ∈ Finset.range (b - 8), V (a - 8) j else 0
  wh : ∀ a < n + 17, ∀ b < 56, dig T.WH ((β + a) * 56 + b) = if 8 ≤ a ∧ 8 ≤ b then V (b - 8) (a - 8) else 0
  ch : ∀ a < n + 17, ∀ b < 56, dig T.CH ((β + a) * 56 + b) =
    if 8 ≤ b then 4194304 * ∑ j ∈ Finset.range (a - 8), V (b - 8) j else 0

/-- The bound that a passing leaf gives, for every translate by quarters: offset `(X, Y)` in units `2^-24`,
tilt `tan (θ/2) = τ / 2^20`. -/
def Good (μ : Measure (ℝ × ℝ)) (ε : ENNReal) (n : ℕ) (X Y τ : ℝ) : Prop :=
  ∀ g h : ℤ, -4 ≤ g → g ≤ n + 3 → -4 ≤ h → h ≤ n + 3 →
    μ (openSq 1 ((g : ℝ) / 4 + X / 2 ^ 24, (h : ℝ) / 4 + Y / 2 ^ 24) (cos (ang (τ / 2 ^ 20))) (sin (ang (τ / 2 ^ 20)))) ≤ 1 + ε

/-! The mass of the box (proved). -/

theorem quarter_vol (b : ℕ) : volume (Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) = 1 / 4 := by
  rw [Real.volume_Icc, show ((b : ℝ) + 1) / 4 - b / 4 = 1 / 4 by ring, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

theorem mem_quarter {n a b : ℕ} (ha : a ≤ n) (hb : b < n) {y : ℝ} (hy : y ∈ Icc ((b : ℝ) / 4) ((b + 1 : ℝ) / 4)) :
    (a : ℝ) / 4 ∈ Icc (0 : ℝ) ((n : ℝ) / 4) ∧ y ∈ Icc (0 : ℝ) ((n : ℝ) / 4) := by
  have h1 : (a : ℝ) ≤ n := by exact_mod_cast ha
  have h2 : (b : ℝ) + 1 ≤ n := by exact_mod_cast hb
  have h3 : (0 : ℝ) ≤ b := Nat.cast_nonneg b
  have h4 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  exact ⟨⟨by positivity, by linarith⟩, by linarith [hy.1], by linarith [hy.2]⟩

theorem measV (a : ℝ) : Measurable (fun y : ℝ => (a, y)) := measurable_const.prodMk measurable_id
theorem measH (a : ℝ) : Measurable (fun x : ℝ => (x, a)) := measurable_id.prodMk measurable_const
theorem measBox (L : ℝ) : MeasurableSet (SquareCover.box L) := measurableSet_Icc.prod measurableSet_Icc

theorem segV_box {n a b : ℕ} (ha : a ≤ n) (hb : b < n) : segV a b (SquareCover.box ((n : ℝ) / 4)) = 1 / 4 := by
  rw [segV, Measure.map_apply (measV _) (measBox _), Measure.restrict_apply (measV _ (measBox _)), ← quarter_vol b]
  congr 1
  ext y
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨mem_quarter ha hb h, h⟩

theorem segH_box {n a b : ℕ} (ha : a ≤ n) (hb : b < n) : segH a b (SquareCover.box ((n : ℝ) / 4)) = 1 / 4 := by
  rw [segH, Measure.map_apply (measH _) (measBox _), Measure.restrict_apply (measH _ (measBox _)), ← quarter_vol b]
  congr 1
  ext y
  constructor
  · exact fun h => h.2
  · exact fun h => ⟨(mem_quarter ha hb h).symm, h⟩

theorem lineMeasure_box {V : ℕ → ℕ → ℕ} {n W : ℕ} :
    lineMeasure V n W (SquareCover.box ((n : ℝ) / 4)) = (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range n, (V a b : ENNReal)) / (2 * W) := by
  rw [lineMeasure, sum_apply, ENNReal.div_eq_inv_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b hb => ?_
  have ha := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
  have hb := Finset.mem_range.1 hb
  rw [_root_.smul_apply, add_apply, segV_box ha hb, segH_box ha hb, smul_eq_mul, ENNReal.div_eq_inv_mul,
    ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num))]
  have : (1 / 4 + 1 / 4 : ENNReal) = 2⁻¹ := by
    rw [one_div, ← two_mul, show (4 : ENNReal) = 2 * 2 by norm_num, ENNReal.mul_inv (.inl (by norm_num)) (.inl (by norm_num)),
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]
  rw [this]; ring

/-- **Conclusion for one `k`**. -/
theorem cover_bound {V : ℕ → ℕ → ℕ} {W e k : ℕ} (hk : 0 < k)
    (hS1 : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → lineMeasure V (4 * k) W (openSq 1 z c s) ≤ 1 + e / 1000000)
    (hmass : ((k ^ 2 + 3 : ℕ) : ENNReal) * (1 + e / 1000000) <
      (∑ a ∈ Finset.range (4 * k + 1), ∑ b ∈ Finset.range (4 * k), (V a b : ENNReal)) / (2 * W)) {L : ℝ} (hL : (k : ℝ) < L) :
    ¬ Covers (k ^ 2 + 3) (SquareCover.box L) := by
  refine C3.uniform_principle (lineMeasure V (4 * k) W) k L (k ^ 2 + 3) (e / 1000000) (by exact_mod_cast hk) hL ?_ hS1 ?_
  · exact ENNReal.div_ne_top (ENNReal.natCast_ne_top e) (by norm_num)
  · have := lineMeasure_box (V := V) (n := 4 * k) (W := W)
    rw [show ((4 * k : ℕ) : ℝ) / 4 = k by push_cast; ring] at this
    rw [this]; exact hmass

end SquareCover.Sound
