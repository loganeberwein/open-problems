/-
  The measure `layer k`, for every `k ≥ 7`, and its mass `k² + 2.279`.

  Weights are in units `1/10000`; lengths in units `1/4`.
  * area density 1 on `[3/2, k - 3/2]²`;
  * at each corner (mirror images `refl`): the segments `patchH`, their transposes, the points `patchP`;
  * along each side: on the lines `x = 2, …, k-2` line density `lineW` up to height `5/4`, and
    uniform horizontal segments `[2, k-2] × {h}`, `h = 0, 3/4, 1, 5/4`, of density `layerW`.
-/
import SquareCover.Layer.Principle
import Mathlib.Tactic.FieldSimp

namespace SquareCover.Layer

open MeasureTheory Set

/-- `(i, j, w)`: the segment `[i/4, (i+1)/4] × {j/4}` with density `w/10000`. -/
def patchH : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 4865), (0, 4, 6465), (1, 0, 4585), (1, 4, 5121), (2, 0, 4663), (2, 4, 4126), (3, 0,
   4225), (3, 4, 3182), (4, 0, 4572), (4, 4, 4647), (4, 7, 207), (5, 0, 4336), (5, 4, 2255), (5,
   5, 424), (5, 6, 2), (6, 0, 3130), (6, 1, 1154), (6, 4, 44), (6, 5, 3251), (7, 0, 3184), (7,
   3, 646), (7, 4, 1836), (7, 5, 1253)]

/-- `(i, j, w)`: the point `(i/4, j/4)` with mass `w/10000`. -/
def patchP : List (ℕ × ℕ × ℕ) :=
  [(0, 0, 531), (0, 3, 142), (0, 4, 17), (0, 5, 40), (0, 7, 176), (1, 6, 62), (3, 0, 142), (4,
   0, 17), (4, 4, 538), (5, 0, 40), (6, 1, 62), (7, 0, 176)]

/-- `(i, w)`: density `w/10000` at heights `[i/4, (i+1)/4]` on the lines orthogonal to the side. -/
def lineW : List (ℕ × ℕ) := [(0, 6756), (1, 6438), (2, 3662), (3, 5000), (4, 6816)]

/-- `(j, w)`: density `w/10000` at height `j/4` on the lines parallel to the side. -/
def layerW : List (ℕ × ℕ) := [(0, 4188), (3, 348), (4, 2068), (5, 1228)]

/-- Density `w/10000` on the segment `f '' [a, b]` (`f` an isometry onto a line). -/
noncomputable def seg (w : ℕ) (a b : ℝ) (f : ℝ → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  ((w : ENNReal) / 10000) • (volume.restrict (Icc a b)).map f

/-- The part at the corner `(σ, τ)`. -/
noncomputable def cornerPart (k : ℕ) (σ τ : Bool) : Measure (ℝ × ℝ) :=
  (patchH.map fun d => seg d.2.2 (d.1 / 4) ((d.1 + 1) / 4)
      fun t => (refl σ k t, refl τ k (d.2.1 / 4))).sum
  + (patchH.map fun d => seg d.2.2 (d.1 / 4) ((d.1 + 1) / 4)
      fun t => (refl σ k (d.2.1 / 4), refl τ k t)).sum
  + (patchP.map fun d => ((d.2.2 : ENNReal) / 10000) •
      Measure.dirac ((refl σ k (d.1 / 4), refl τ k (d.2.1 / 4)) : ℝ × ℝ)).sum

/-- The part along one horizontal and one vertical side. -/
noncomputable def sidePart (k : ℕ) (τ : Bool) : Measure (ℝ × ℝ) :=
  ∑ x ∈ Finset.Icc 2 (k - 2),
      ((lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), refl τ k t)).sum
      + (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => (refl τ k t, (x : ℝ))).sum)
  + ((layerW.map fun d => seg d.2 2 (k - 2) fun t => (t, refl τ k (d.1 / 4))).sum
    + (layerW.map fun d => seg d.2 2 (k - 2) fun t => (refl τ k (d.1 / 4), t)).sum)

/-- **The measure.** -/
noncomputable def layer (k : ℕ) : Measure (ℝ × ℝ) :=
  volume.restrict (Icc (3 / 2 : ℝ) (k - 3 / 2) ×ˢ Icc (3 / 2 : ℝ) (k - 3 / 2))
  + ∑ σ : Bool, ∑ τ : Bool, cornerPart k σ τ + ∑ τ : Bool, sidePart k τ

/-! ### Its mass -/

theorem box_measurable (k : ℝ) : MeasurableSet (box k) := measurableSet_Icc.prod measurableSet_Icc

theorem seg_box (w : ℕ) (a b k : ℝ) (f : ℝ → ℝ × ℝ) (hf : Measurable f)
    (h : ∀ t ∈ Icc a b, f t ∈ box k) :
    seg w a b f (box k) = (w : ENNReal) * (ENNReal.ofReal (b - a) / 10000) := by
  have hs : f ⁻¹' box k ∩ Icc a b = Icc a b := inter_eq_right.2 h
  rw [seg, _root_.smul_apply, Measure.map_apply hf (box_measurable k),
    Measure.restrict_apply (hf (box_measurable k)), hs, Real.volume_Icc, smul_eq_mul,
    ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
  ring

theorem list_apply {α : Type} (l : List α) (m : α → Measure (ℝ × ℝ)) (A : Set (ℝ × ℝ)) :
    (l.map m).sum A = (l.map fun d => m d A).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

theorem list_mass {α : Type} (l : List α) (m : α → Measure (ℝ × ℝ)) (g : α → ℕ) (C : ENNReal)
    (A : Set (ℝ × ℝ)) (h : ∀ d ∈ l, m d A = (g d : ENNReal) * C) :
    (l.map m).sum A = ((l.map g).sum : ℕ) * C := by
  rw [list_apply]
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, add_mul]
    rw [h a (by simp), ih fun d hd => h d (by simp [hd])]

theorem refl_mem (σ : Bool) (k x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ k) : refl σ k x ∈ Icc (0 : ℝ) k := by
  cases σ <;> simp only [refl, Bool.cond_true, Bool.cond_false, mem_Icc] <;> constructor <;> linarith

theorem refl_measurable (σ : Bool) (k : ℝ) : Measurable (refl σ k) := by
  cases σ
  · exact measurable_id
  · exact measurable_const.sub measurable_id

theorem patchH_small : ∀ d ∈ patchH, d.1 ≤ 7 ∧ d.2.1 ≤ 7 := by decide
theorem patchP_small : ∀ d ∈ patchP, d.1 ≤ 7 ∧ d.2.1 ≤ 7 := by decide
theorem lineW_small : ∀ d ∈ lineW, d.1 ≤ 4 := by decide
theorem layerW_small : ∀ d ∈ layerW, d.1 ≤ 5 := by decide

theorem quarter (i : ℝ) : ENNReal.ofReal ((i + 1) / 4 - i / 4) = 4⁻¹ := by
  rw [show (i + 1) / 4 - i / 4 = (4 : ℝ)⁻¹ by ring, ENNReal.ofReal_inv_of_pos (by norm_num)]
  norm_num

theorem cornerPart_mass (k : ℕ) (hk : 7 ≤ k) (σ τ : Bool) :
    cornerPart k σ τ (box k)
      = 2 * (68173 * (4⁻¹ / 10000)) + 1943 * (1 / 10000) := by
  have hk' : (7 : ℝ) ≤ k := by exact_mod_cast hk
  have sH : (patchH.map fun d => d.2.2).sum = 68173 := by decide
  have sP : (patchP.map fun d => d.2.2).sum = 1943 := by decide
  have h1 : (patchH.map fun d => seg d.2.2 (d.1 / 4) ((d.1 + 1) / 4)
      fun t => (refl σ k t, refl τ k (d.2.1 / 4))).sum (box k) = (68173 : ℕ) * (4⁻¹ / 10000) := by
    rw [list_mass _ _ (fun d => d.2.2) (4⁻¹ / 10000) _ ?_, sH]
    intro d hd
    obtain ⟨a, b⟩ := patchH_small d hd
    have a' : (d.1 : ℝ) ≤ 7 := by exact_mod_cast a
    have b' : (d.2.1 : ℝ) ≤ 7 := by exact_mod_cast b
    have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ d.2.1 := Nat.cast_nonneg _
    rw [seg_box _ _ _ _ _ ((refl_measurable σ k).prodMk measurable_const) ?_, quarter]
    rintro t ⟨t1, t2⟩
    exact ⟨refl_mem σ k t (by linarith) (by linarith), refl_mem τ k _ (by linarith) (by linarith)⟩
  have h2 : (patchH.map fun d => seg d.2.2 (d.1 / 4) ((d.1 + 1) / 4)
      fun t => (refl σ k (d.2.1 / 4), refl τ k t)).sum (box k) = (68173 : ℕ) * (4⁻¹ / 10000) := by
    rw [list_mass _ _ (fun d => d.2.2) (4⁻¹ / 10000) _ ?_, sH]
    intro d hd
    obtain ⟨a, b⟩ := patchH_small d hd
    have a' : (d.1 : ℝ) ≤ 7 := by exact_mod_cast a
    have b' : (d.2.1 : ℝ) ≤ 7 := by exact_mod_cast b
    have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ d.2.1 := Nat.cast_nonneg _
    rw [seg_box _ _ _ _ _ (measurable_const.prodMk (refl_measurable τ k)) ?_, quarter]
    rintro t ⟨t1, t2⟩
    exact ⟨refl_mem σ k _ (by linarith) (by linarith), refl_mem τ k t (by linarith) (by linarith)⟩
  have h3 : (patchP.map fun d => ((d.2.2 : ENNReal) / 10000) •
      Measure.dirac ((refl σ k (d.1 / 4), refl τ k (d.2.1 / 4)) : ℝ × ℝ)).sum (box k)
      = (1943 : ℕ) * (1 / 10000) := by
    rw [list_mass _ _ (fun d => d.2.2) (1 / 10000) _ ?_, sP]
    intro d hd
    obtain ⟨a, b⟩ := patchP_small d hd
    have a' : (d.1 : ℝ) ≤ 7 := by exact_mod_cast a
    have b' : (d.2.1 : ℝ) ≤ 7 := by exact_mod_cast b
    have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    have b0 : (0 : ℝ) ≤ d.2.1 := Nat.cast_nonneg _
    have hm : ((refl σ k (d.1 / 4), refl τ k (d.2.1 / 4)) : ℝ × ℝ) ∈ box k :=
      ⟨refl_mem σ k _ (by linarith) (by linarith), refl_mem τ k _ (by linarith) (by linarith)⟩
    rw [_root_.smul_apply, Measure.dirac_apply' _ (box_measurable k), indicator_of_mem hm]
    simp [div_eq_mul_inv]
  rw [cornerPart, _root_.add_apply, _root_.add_apply, h1, h2, h3]
  push_cast; ring

theorem sidePart_mass (n : ℕ) (τ : Bool) :
    sidePart (n + 7) τ (box (n + 7 : ℕ))
      = (n + 4) * (2 * (28672 * (4⁻¹ / 10000))) + 2 * (7832 * ((n + 3) / 10000)) := by
  set k := n + 7 with hk
  have hk' : (k : ℝ) = n + 7 := by rw [hk]; push_cast; ring
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have sL : (lineW.map fun d => d.2).sum = 28672 := by decide
  have sB : (layerW.map fun d => d.2).sum = 7832 := by decide
  have h1 : ∀ x ∈ Finset.Icc 2 (k - 2),
      ((lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => ((x : ℝ), refl τ k t)).sum
      + (lineW.map fun d => seg d.2 (d.1 / 4) ((d.1 + 1) / 4) fun t => (refl τ k t, (x : ℝ))).sum)
        (box k) = 2 * ((28672 : ℕ) * (4⁻¹ / 10000)) := by
    intro x hx
    rw [Finset.mem_Icc] at hx
    have x0 : (0 : ℝ) ≤ x := Nat.cast_nonneg _
    have x1 : (x : ℝ) ≤ k := by exact_mod_cast (show x ≤ k by omega)
    rw [_root_.add_apply, list_mass _ _ (fun d => d.2) (4⁻¹ / 10000) _ ?_,
      list_mass _ _ (fun d => d.2) (4⁻¹ / 10000) _ ?_, sL]
    · ring
    all_goals
      intro d hd
      have a := lineW_small d hd
      have a' : (d.1 : ℝ) ≤ 4 := by exact_mod_cast a
      have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    · rw [seg_box _ _ _ _ _ ((refl_measurable τ k).prodMk measurable_const) ?_, quarter]
      rintro t ⟨t1, t2⟩
      exact ⟨refl_mem τ k t (by linarith) (by linarith), x0, x1⟩
    · rw [seg_box _ _ _ _ _ (measurable_const.prodMk (refl_measurable τ k)) ?_, quarter]
      rintro t ⟨t1, t2⟩
      exact ⟨⟨x0, x1⟩, refl_mem τ k t (by linarith) (by linarith)⟩
  have len : ENNReal.ofReal ((k : ℝ) - 2 - 2) = n + 3 := by
    rw [show (k : ℝ) - 2 - 2 = ((n + 3 : ℕ) : ℝ) by rw [hk']; push_cast; ring,
      ENNReal.ofReal_natCast]
    push_cast; ring
  have h2 : ((layerW.map fun d => seg d.2 2 (k - 2) fun t => (t, refl τ k (d.1 / 4))).sum
      + (layerW.map fun d => seg d.2 2 (k - 2) fun t => (refl τ k (d.1 / 4), t)).sum) (box k)
      = 2 * ((7832 : ℕ) * ((n + 3) / 10000)) := by
    rw [_root_.add_apply, list_mass _ _ (fun d => d.2) ((n + 3) / 10000) _ ?_,
      list_mass _ _ (fun d => d.2) ((n + 3) / 10000) _ ?_, sB]
    · ring
    all_goals
      intro d hd
      have a := layerW_small d hd
      have a' : (d.1 : ℝ) ≤ 5 := by exact_mod_cast a
      have a0 : (0 : ℝ) ≤ d.1 := Nat.cast_nonneg _
    · rw [seg_box _ _ _ _ _ (measurable_const.prodMk measurable_id') ?_, len]
      rintro t ⟨t1, t2⟩
      exact ⟨refl_mem τ k _ (by linarith) (by linarith), by linarith, by linarith⟩
    · rw [seg_box _ _ _ _ _ (measurable_id'.prodMk measurable_const) ?_, len]
      rintro t ⟨t1, t2⟩
      exact ⟨⟨by linarith, by linarith⟩, refl_mem τ k _ (by linarith) (by linarith)⟩
  rw [sidePart, _root_.add_apply, h2, _root_.sum_apply, Finset.sum_congr rfl h1,
    Finset.sum_const, Nat.card_Icc, show k - 2 + 1 - 2 = n + 4 by omega, nsmul_eq_mul]
  push_cast; ring

theorem area_mass (n : ℕ) :
    volume.restrict (Icc (3 / 2 : ℝ) ((n + 7 : ℕ) - 3 / 2) ×ˢ Icc (3 / 2 : ℝ) ((n + 7 : ℕ) - 3 / 2))
      (box (n + 7 : ℕ)) = (n + 4) * (n + 4) := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hs : box ((n + 7 : ℕ) : ℝ) ∩ Icc (3 / 2 : ℝ) ((n + 7 : ℕ) - 3 / 2) ×ˢ Icc (3 / 2 : ℝ) ((n + 7 : ℕ) - 3 / 2)
      = Icc (3 / 2 : ℝ) ((n + 7 : ℕ) - 3 / 2) ×ˢ Icc (3 / 2 : ℝ) ((n + 7 : ℕ) - 3 / 2) := by
    apply inter_eq_right.2
    rintro p ⟨⟨a, b⟩, d, e⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  rw [Measure.restrict_apply (box_measurable _), hs, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc,
    show ((n + 7 : ℕ) : ℝ) - 3 / 2 - 3 / 2 = ((n + 4 : ℕ) : ℝ) by push_cast; ring,
    ENNReal.ofReal_natCast]
  push_cast; ring

/-- **The mass**: `layer k [0,k]² = k² + 2.279` for `k = n + 7`. -/
theorem layer_mass (n : ℕ) :
    layer (n + 7) (box (n + 7 : ℕ)) = ((((n + 7 : ℕ) : NNReal) ^ 2 + 2279 / 1000 : NNReal) : ENNReal) := by
  rw [layer, _root_.add_apply, _root_.add_apply, area_mass, _root_.sum_apply,
    _root_.sum_apply]
  simp only [Fintype.sum_bool, _root_.add_apply, cornerPart_mass (n + 7) (by omega), sidePart_mass]
  have e4 : (4⁻¹ : ENNReal) = ((4⁻¹ : NNReal) : ENNReal) := by
    rw [ENNReal.coe_inv (by norm_num)]; norm_num
  have e5 : (4⁻¹ / 10000 : ENNReal) = ((1 / 40000 : NNReal) : ENNReal) := by
    rw [e4, show (10000 : ENNReal) = ((10000 : NNReal) : ENNReal) by norm_num,
      ← ENNReal.coe_div (by norm_num)]
    congr 1; norm_num
  have e6 : (1 / 10000 : ENNReal) = ((1 / 10000 : NNReal) : ENNReal) := by
    rw [ENNReal.coe_div (by norm_num)]; norm_num
  have e7 : ((n + 3) / 10000 : ENNReal) = (((n + 3) / 10000 : NNReal) : ENNReal) := by
    rw [ENNReal.coe_div (by norm_num)]; push_cast; ring
  rw [e5, e6, e7]
  norm_cast
  push_cast
  rw [← NNReal.coe_inj]
  push_cast
  ring

/-! ### The theorem, from the two mass inequalities -/

/-- Mass `≤ 1` for squares that miss the corner patches. -/
def SideInequality (k : ℕ) : Prop := ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
  Disjoint (openSq 1 z c s) (patches k) → layer k (openSq 1 z c s) ≤ 1

/-- Mass `≤ 1 + 1/500` for all squares. -/
def CornerInequality (k : ℕ) : Prop := ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
  layer k (openSq 1 z c s) ≤ 1 + 1 / 500

/-- **`S(k² + 2) = k` for `k ≥ 7`, given the two inequalities.** -/
theorem S_layer (k : ℕ) (hk : 7 ≤ k) (h1 : SideInequality k) (h2 : CornerInequality k) :
    IsGreatest {L : ℝ | Covers (k ^ 2 + 2) (box L)} k := by
  constructor
  · obtain ⟨P, hP⟩ := covers_grid k (by omega)
    refine ⟨fun i => if h : i.1 < k * k then P ⟨i.1, h⟩ else ⟨(0, 0), 1, 0, by norm_num⟩, ?_⟩
    intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hP hp)
    refine mem_iUnion.2 ⟨⟨i.1, by have := i.2; rw [pow_two]; omega⟩, ?_⟩
    simpa only [i.2, dite_true] using hi
  · intro L hL
    by_contra hlt
    push Not at hlt
    refine tolerant_principle (layer k) k (k ^ 2 + 2) 51 L (1 / 500) (by omega) hlt (by omega)
      h1 h2 ?_ hL
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 7 := ⟨k - 7, by omega⟩
    rw [layer_mass]
    have e : (1 / 500 : ENNReal) = ((1 / 500 : NNReal) : ENNReal) := by
      rw [ENNReal.coe_div (by norm_num)]; norm_num
    rw [e]
    norm_cast
    rw [← NNReal.coe_lt_coe]
    push_cast
    linarith

end SquareCover.Layer
