/-
  General `k ≥ 3`: `k² + 1` closed unit squares cannot cover a square of side greater than `k`,
  **given** the two local inequalities (S) and (C) of the paper (`LocalS`, `LocalC` below).
  Those two inequalities are NOT proved here.

  The measure: area on `[0,k]²` with density `1 - w x - w (k-x) - w y - w (k-y)`, plus a unit
  segment with density `lam` (or `lamc` at the corners) standing inward at every integer point
  of every side.
-/
import SquareCover.Principle
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.LinearAlgebra.Determinant
import Mathlib.Tactic.NormNum

namespace SquareCover.Gen

open MeasureTheory Set

/-! ### The densities -/

/-- `λ` on the quarters of `[0,1]`: `.53, .45, .28, 0`. -/
noncomputable def lam (t : ℝ) : ℝ :=
  (Iio (1/4)).indicator (fun _ => 53/100) t + (Ico (1/4) (1/2)).indicator (fun _ => 45/100) t
    + (Ico (1/2) (3/4)).indicator (fun _ => 28/100) t

/-- `λᶜ`, used on the segments through the corners: `.41, .45, .28, 0`. -/
noncomputable def lamc (t : ℝ) : ℝ :=
  (Iio (1/4)).indicator (fun _ => 41/100) t + (Ico (1/4) (1/2)).indicator (fun _ => 45/100) t
    + (Ico (1/2) (3/4)).indicator (fun _ => 28/100) t

/-- `w` on the quarters of `[0,1]`: `0, .5, .5, .26`, zero elsewhere. -/
noncomputable def w (t : ℝ) : ℝ :=
  (Ico (1/4) (1/2)).indicator (fun _ => 1/2) t + (Ico (1/2) (3/4)).indicator (fun _ => 1/2) t
    + (Ico (3/4) 1).indicator (fun _ => 26/100) t

theorem lam_meas : Measurable lam := by
  unfold lam
  exact ((measurable_const.indicator measurableSet_Iio).add
    (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.indicator measurableSet_Ico)

theorem lamc_meas : Measurable lamc := by
  unfold lamc
  exact ((measurable_const.indicator measurableSet_Iio).add
    (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.indicator measurableSet_Ico)

theorem w_meas : Measurable w := by
  unfold w
  exact ((measurable_const.indicator measurableSet_Ico).add
    (measurable_const.indicator measurableSet_Ico)).add
    (measurable_const.indicator measurableSet_Ico)

theorem lam_bounds (t : ℝ) : 0 ≤ lamc t ∧ lamc t ≤ lam t ∧ lam t ≤ 1 ∧ (3/4 ≤ t → lam t = 0) := by
  simp only [lam, lamc, indicator_apply, mem_Iio, mem_Ico]
  refine ⟨?_, ?_, ?_, fun h => ?_⟩ <;> split_ifs <;> (try norm_num) <;> (exfalso; grind)

theorem w_bounds (t : ℝ) : 0 ≤ w t ∧ w t ≤ 1/2 ∧ (t < 1/4 → w t = 0) ∧ (1 ≤ t → w t = 0) := by
  simp only [w, indicator_apply, mem_Ico]
  refine ⟨?_, ?_, fun h => ?_, fun h => ?_⟩ <;> split_ifs <;> (try norm_num) <;>
    (exfalso; grind)

/-! ### Segment masses and the two local inequalities -/

/-- Mass that the segment `e '' (0,1)` with density `d` puts into `Q`. -/
noncomputable def S (d : ℝ → ℝ) (e : ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)) : ℝ :=
  ∫ t in Ioo (0:ℝ) 1, (e ⁻¹' Q).indicator d t

/-- **(S)** of the paper: the `λ`-mass of a unit square on the segments `{j} × (0,1)`, `j ∈ ℤ`,
is at most `|Q ∩ {y < 0}| + ∫_Q w(y)`. -/
def LocalS : Prop :=
  ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → ∀ J : Finset ℤ,
    ∑ j ∈ J, S lam (fun t => ((j : ℝ), t)) (openSq 1 z c s)
      ≤ ∫ p in openSq 1 z c s, ((Iio 0).indicator (fun _ => (1:ℝ)) p.2 + w p.2)

/-- The weight function of the right side of (C): `w x + w y` in the closed quadrant, `1` outside (the axes have measure zero). -/
noncomputable def G (p : ℝ × ℝ) : ℝ := if 0 ≤ p.1 ∧ 0 ≤ p.2 then w p.1 + w p.2 else 1

/-- **(C)** of the paper, the corner inequality. -/
def LocalC : Prop :=
  ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → ∀ J I : Finset ℕ,
    let T1 := ∑ j ∈ J, S (if j = 0 then lamc else lam) (fun t => ((j : ℝ), t)) (openSq 1 z c s)
    let T2 := ∑ i ∈ I, S (if i = 0 then lamc else lam) (fun t => (t, (i : ℝ))) (openSq 1 z c s)
    0 < T1 → 0 < T2 → T1 + T2 ≤ ∫ p in openSq 1 z c s, G p

/-! ### The squares -/

theorem openSq_measurable (z : ℝ × ℝ) (c s : ℝ) : MeasurableSet (openSq 1 z c s) := by
  have h1 : Continuous fun p => |uc z c s p| := by unfold uc; fun_prop
  have h2 : Continuous fun p => |vc z c s p| := by unfold vc; fun_prop
  exact ((isOpen_lt h1 continuous_const).inter (isOpen_lt h2 continuous_const)).measurableSet

/-- Two points of an open unit square are less than `√2` apart. -/
theorem openSq_diam {z : ℝ × ℝ} {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) {p q : ℝ × ℝ}
    (hp : p ∈ openSq 1 z c s) (hq : q ∈ openSq 1 z c s) : (p.2 - q.2) ^ 2 < 2 := by
  have e : (uc z c s p - uc z c s q) ^ 2 + (vc z c s p - vc z c s q) ^ 2
      = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    simp only [uc, vc]; linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * hu
  have a1 := abs_lt.1 hp.1; have a2 := abs_lt.1 hp.2
  have b1 := abs_lt.1 hq.1; have b2 := abs_lt.1 hq.2
  have U : (uc z c s p - uc z c s q) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  have V : (vc z c s p - vc z c s q) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  nlinarith [sq_nonneg (p.1 - q.1)]

theorem openSq_diam' {z : ℝ × ℝ} {c s : ℝ} (hu : c ^ 2 + s ^ 2 = 1) {p q : ℝ × ℝ}
    (hp : p ∈ openSq 1 z c s) (hq : q ∈ openSq 1 z c s) : (p.1 - q.1) ^ 2 < 2 := by
  have e : (uc z c s p - uc z c s q) ^ 2 + (vc z c s p - vc z c s q) ^ 2
      = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
    simp only [uc, vc]; linear_combination ((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2) * hu
  have a1 := abs_lt.1 hp.1; have a2 := abs_lt.1 hp.2
  have b1 := abs_lt.1 hq.1; have b2 := abs_lt.1 hq.2
  have U : (uc z c s p - uc z c s q) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  have V : (vc z c s p - vc z c s q) ^ 2 < 1 := (sq_lt_one_iff_abs_lt_one _).2
    (abs_lt.2 ⟨by linarith, by linarith⟩)
  nlinarith [sq_nonneg (p.2 - q.2)]

/-- An open unit square has area `1`. -/
theorem openSq_volume (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) :
    volume (openSq 1 z c s) = 1 := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![c, s; -s, c]
  let f : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ := Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) M
  have hf : ∀ p : ℝ × ℝ, f p = (c * p.1 + s * p.2, -s * p.1 + c * p.2) := by
    intro p
    simp [f, M, Matrix.toLin_finTwoProd_apply]
  have hdet : LinearMap.det f = 1 := by
    rw [LinearMap.det_toLin, Matrix.det_fin_two_of]; linear_combination hu
  have e : openSq 1 z c s
      = (fun p => p + -z) ⁻¹' (f ⁻¹' (Ioo (-(1/2)) (1/2) ×ˢ Ioo (-(1/2)) (1/2))) := by
    ext p
    have h1 : c * (p.1 + -z.1) + s * (p.2 + -z.2) = uc z c s p := by unfold uc; ring
    have h2 : -s * (p.1 + -z.1) + c * (p.2 + -z.2) = vc z c s p := by unfold vc; ring
    simp only [openSq, mem_setOf_eq, mem_preimage, hf, mem_prod, mem_Ioo, Prod.fst_add,
      Prod.snd_add, Prod.fst_neg, Prod.snd_neg, h1, h2, abs_lt]
  rw [e, Measure.volume_eq_prod, measure_preimage_add_right,
    Measure.addHaar_preimage_linearMap _ (by rw [hdet]; exact one_ne_zero), hdet,
    Measure.prod_prod]
  norm_num

/-! ### The measure -/

variable (k : ℕ)

noncomputable def rho (p : ℝ × ℝ) : ℝ := 1 - w p.1 - w (k - p.1) - w p.2 - w (k - p.2)

noncomputable def dens (j : ℕ) : ℝ → ℝ := if j = 0 ∨ j = k then lamc else lam

def bot (j : ℕ) (t : ℝ) : ℝ × ℝ := (j, t)
def top (j : ℕ) (t : ℝ) : ℝ × ℝ := (j, k - t)
def lft (j : ℕ) (t : ℝ) : ℝ × ℝ := (t, j)
def rgt (j : ℕ) (t : ℝ) : ℝ × ℝ := (k - t, j)

noncomputable def side (e : ℕ → ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)) : ℝ :=
  ∑ j ∈ Finset.range (k + 1), S (dens k j) (e j) Q

noncomputable def area (Q : Set (ℝ × ℝ)) : ℝ := ∫ p in Q ∩ box k, rho k p

/-- The mass of `Q`. -/
noncomputable def F (Q : Set (ℝ × ℝ)) : ℝ :=
  area k Q + side k bot Q + side k (top k) Q + side k lft Q + side k (rgt k) Q

theorem rho_meas : Measurable (rho k) :=
  (((measurable_const.sub (w_meas.comp measurable_fst)).sub
    (w_meas.comp (measurable_const.sub measurable_fst))).sub (w_meas.comp measurable_snd)).sub
    (w_meas.comp (measurable_const.sub measurable_snd))

theorem dens_meas (j : ℕ) : Measurable (dens k j) := by
  unfold dens; split
  · exact lamc_meas
  · exact lam_meas

theorem dens_bounds (j : ℕ) (t : ℝ) : 0 ≤ dens k j t ∧ dens k j t ≤ lam t ∧ dens k j t ≤ 1 := by
  obtain ⟨h0, h1, h2, _⟩ := lam_bounds t
  unfold dens; split
  · exact ⟨h0, h1, h1.trans h2⟩
  · exact ⟨h0.trans h1, le_rfl, h2⟩

/-- Near one side only: `w x` and `w (k - x)` are never both positive when `k ≥ 2`. -/
theorem w_pair (hk : 2 ≤ k) (x : ℝ) : w x + w (k - x) ≤ 1/2 := by
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  rcases lt_or_ge x 1 with h | h
  · rw [(w_bounds (k - x)).2.2.2 (by linarith)]
    linarith [(w_bounds x).2.1]
  · rw [(w_bounds x).2.2.2 h]
    linarith [(w_bounds (k - x)).2.1]

theorem rho_nonneg (hk : 2 ≤ k) (p : ℝ × ℝ) : 0 ≤ rho k p := by
  have h1 := w_pair k hk p.1
  have h2 := w_pair k hk p.2
  unfold rho; linarith

theorem integrable_of_bounded {α : Type*} [MeasurableSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    (f : α → ℝ) (hf : Measurable f) (C : ℝ) (hC : ∀ x, |f x| ≤ C) : Integrable f μ :=
  Integrable.of_bound hf.aestronglyMeasurable C (Filter.Eventually.of_forall fun x => by
    simpa [Real.norm_eq_abs] using hC x)

theorem S_nonneg (j : ℕ) (e : ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)) : 0 ≤ S (dens k j) e Q :=
  integral_nonneg fun t => indicator_nonneg (fun t _ => (dens_bounds k j t).1) t

theorem side_nonneg (e : ℕ → ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ)) : 0 ≤ side k e Q :=
  Finset.sum_nonneg fun j _ => S_nonneg k j (e j) Q

/-- A segment puts mass into `Q` only if `Q` contains one of its points with `t < 3/4`. -/
theorem side_pos {e : ℕ → ℝ → ℝ × ℝ} {Q : Set (ℝ × ℝ)} (h : 0 < side k e Q) :
    ∃ j ≤ k, ∃ t ∈ Ioo (0:ℝ) 1, t < 3/4 ∧ e j t ∈ Q := by
  by_contra hc
  push Not at hc
  refine h.ne' (Finset.sum_eq_zero fun j hj => ?_)
  refine setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_
  by_cases hm : t ∈ e j ⁻¹' Q
  · rw [indicator_of_mem hm]
    have h34 : 3/4 ≤ t := by
      by_contra h'
      exact hc j (by simpa using Finset.mem_range_succ_iff.1 hj) t ht (not_le.1 h') hm
    have := (dens_bounds k j t).2.1
    rw [(lam_bounds t).2.2.2 h34] at this
    exact le_antisymm this (dens_bounds k j t).1
  · exact indicator_of_notMem hm _

/-! ### Reflections -/

def rx (p : ℝ × ℝ) : ℝ × ℝ := (k - p.1, p.2)
def ry (p : ℝ × ℝ) : ℝ × ℝ := (p.1, k - p.2)

theorem rx_openSq (z : ℝ × ℝ) (c s : ℝ) :
    rx k ⁻¹' openSq 1 z c s = openSq 1 (k - z.1, z.2) c (-s) := by
  ext p
  have h1 : uc z c s (rx k p) = -uc (k - z.1, z.2) c (-s) p := by simp only [uc, rx]; ring
  have h2 : vc z c s (rx k p) = vc (k - z.1, z.2) c (-s) p := by simp only [vc, rx]; ring
  simp only [openSq, mem_preimage, mem_setOf_eq, h1, h2, abs_neg]

theorem ry_openSq (z : ℝ × ℝ) (c s : ℝ) :
    ry k ⁻¹' openSq 1 z c s = openSq 1 (z.1, k - z.2) c (-s) := by
  ext p
  have h1 : uc z c s (ry k p) = uc (z.1, k - z.2) c (-s) p := by simp only [uc, ry]; ring
  have h2 : vc z c s (ry k p) = -vc (z.1, k - z.2) c (-s) p := by simp only [vc, ry]; ring
  simp only [openSq, mem_preimage, mem_setOf_eq, h1, h2, abs_neg]

theorem sum_reflect (f : ℕ → ℝ) :
    ∑ j ∈ Finset.range (k + 1), f (k - j) = ∑ j ∈ Finset.range (k + 1), f j := by
  simpa using Finset.sum_range_reflect f (k + 1)

theorem dens_reflect (j : ℕ) (hj : j ≤ k) : dens k (k - j) = dens k j := by
  have : (k - j = 0 ∨ k - j = k) ↔ (j = 0 ∨ j = k) := by omega
  unfold dens
  by_cases h : j = 0 ∨ j = k
  · rw [if_pos h, if_pos (this.2 h)]
  · rw [if_neg h, if_neg (mt this.1 h)]

/-- A reflection that maps segment `j` of the family `e` to segment `k - j` of `e'`. -/
theorem side_reflect (r : ℝ × ℝ → ℝ × ℝ) (e e' : ℕ → ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ))
    (h : ∀ j ≤ k, ∀ t, r (e j t) = e' (k - j) t) :
    side k e (r ⁻¹' Q) = side k e' Q := by
  unfold side
  rw [← sum_reflect k (fun j => S (dens k j) (e' j) Q)]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj : j ≤ k := Finset.mem_range_succ_iff.1 hj
  rw [dens_reflect k j hj]
  unfold S
  congr 1; funext t
  have : e j ⁻¹' (r ⁻¹' Q) = e' (k - j) ⁻¹' Q := by
    ext u; simp only [mem_preimage, h j hj u]
  rw [this]

/-- A reflection that maps segment `j` of `e` to segment `j` of `e'`. -/
theorem side_swap (r : ℝ × ℝ → ℝ × ℝ) (e e' : ℕ → ℝ → ℝ × ℝ) (Q : Set (ℝ × ℝ))
    (h : ∀ j t, r (e j t) = e' j t) : side k e (r ⁻¹' Q) = side k e' Q := by
  refine Finset.sum_congr rfl fun j _ => ?_
  have : e j ⁻¹' (r ⁻¹' Q) = e' j ⁻¹' Q := by ext u; simp only [mem_preimage, h j u]
  unfold S; rw [this]

theorem area_reflect (r : ℝ × ℝ → ℝ × ℝ) (hm : MeasurePreserving r) (he : MeasurableEmbedding r)
    (hbox : r ⁻¹' box k = box k) (hrho : ∀ p, rho k (r p) = rho k p) (Q : Set (ℝ × ℝ)) :
    area k (r ⁻¹' Q) = area k Q := by
  unfold area
  have := hm.setIntegral_preimage_emb he (rho k) (Q ∩ box k)
  rw [preimage_inter, hbox] at this
  simpa only [hrho] using this

theorem sub_mp : MeasurePreserving (fun x : ℝ => (k:ℝ) - x) :=
  Measure.measurePreserving_sub_left volume _

theorem sub_emb : MeasurableEmbedding (fun x : ℝ => (k:ℝ) - x) :=
  (MeasurableEquiv.subLeft (k:ℝ)).measurableEmbedding

theorem rx_mp : MeasurePreserving (rx k) := (sub_mp k).prod (MeasurePreserving.id volume)
theorem ry_mp : MeasurePreserving (ry k) := (MeasurePreserving.id volume).prod (sub_mp k)

theorem rx_emb : MeasurableEmbedding (rx k) :=
  ((MeasurableEquiv.subLeft (k:ℝ)).prodCongr (MeasurableEquiv.refl ℝ)).measurableEmbedding
theorem ry_emb : MeasurableEmbedding (ry k) :=
  ((MeasurableEquiv.refl ℝ).prodCongr (MeasurableEquiv.subLeft (k:ℝ))).measurableEmbedding

theorem sub_Icc (x : ℝ) : (k:ℝ) - x ∈ Icc (0:ℝ) k ↔ x ∈ Icc (0:ℝ) k := by
  simp only [mem_Icc]; constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem F_rx (Q : Set (ℝ × ℝ)) : F k (rx k ⁻¹' Q) = F k Q := by
  have hcast : ∀ j ≤ k, (k:ℝ) - (j:ℝ) = ((k - j : ℕ) : ℝ) := fun j hj => (Nat.cast_sub hj).symm
  unfold F
  rw [area_reflect k (rx k) (rx_mp k) (rx_emb k) (by
        ext p; simp only [box, mem_preimage, mem_prod, rx, sub_Icc])
      (fun p => by simp only [rho, rx, sub_sub_cancel]; ring),
    side_reflect k (rx k) bot bot Q (fun j hj t => by simp only [rx, bot, hcast j hj]),
    side_reflect k (rx k) (top k) (top k) Q (fun j hj t => by simp only [rx, top, hcast j hj]),
    side_swap k (rx k) lft (rgt k) Q (fun j t => rfl),
    side_swap k (rx k) (rgt k) lft Q (fun j t => by simp only [rx, rgt, lft, sub_sub_cancel])]
  ring

theorem F_ry (Q : Set (ℝ × ℝ)) : F k (ry k ⁻¹' Q) = F k Q := by
  have hcast : ∀ j ≤ k, (k:ℝ) - (j:ℝ) = ((k - j : ℕ) : ℝ) := fun j hj => (Nat.cast_sub hj).symm
  unfold F
  rw [area_reflect k (ry k) (ry_mp k) (ry_emb k) (by
        ext p; simp only [box, mem_preimage, mem_prod, ry, sub_Icc])
      (fun p => by simp only [rho, ry, sub_sub_cancel]; ring),
    side_swap k (ry k) bot (top k) Q (fun j t => rfl),
    side_swap k (ry k) (top k) bot Q (fun j t => by simp only [ry, top, bot, sub_sub_cancel]),
    side_reflect k (ry k) lft lft Q (fun j hj t => by simp only [ry, lft, hcast j hj]),
    side_reflect k (ry k) (rgt k) (rgt k) Q (fun j hj t => by simp only [ry, rgt, hcast j hj])]
  ring

/-! ### Every open unit square has mass at most 1 -/

theorem S_mono_dens (e : ℝ → ℝ × ℝ) (he : Measurable e) (Q : Set (ℝ × ℝ)) (hQ : MeasurableSet Q)
    (d d' : ℝ → ℝ) (hd : Measurable d) (hd' : Measurable d') (b : ∀ t, |d t| ≤ 1)
    (b' : ∀ t, |d' t| ≤ 1) (h : ∀ t, d t ≤ d' t) : S d e Q ≤ S d' e Q := by
  have int : ∀ f : ℝ → ℝ, Measurable f → (∀ t, |f t| ≤ 1) →
      Integrable ((e ⁻¹' Q).indicator f) (volume.restrict (Ioo 0 1)) := by
    intro f hf bf
    refine integrable_of_bounded _ _ (hf.indicator (he hQ)) 1 fun t => ?_
    by_cases hm : t ∈ e ⁻¹' Q
    · rw [indicator_of_mem hm]; exact bf t
    · rw [indicator_of_notMem hm]; simp
  exact integral_mono (int d hd b) (int d' hd' b') fun t =>
    indicator_le_indicator (h t)

theorem abs_le_one_of (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) : |x| ≤ 1 :=
  abs_le.2 ⟨by linarith, h1⟩

theorem lam_abs (t : ℝ) : |lam t| ≤ 1 :=
  abs_le_one_of _ ((lam_bounds t).1.trans (lam_bounds t).2.1) (lam_bounds t).2.2.1

theorem dens_abs (j : ℕ) (t : ℝ) : |dens k j t| ≤ 1 :=
  abs_le_one_of _ (dens_bounds k j t).1 (dens_bounds k j t).2.2

theorem localS_nat (hS : LocalS) (z : ℝ × ℝ) (c s : ℝ) (hu : c ^ 2 + s ^ 2 = 1) :
    ∑ j ∈ Finset.range (k + 1), S lam (bot j) (openSq 1 z c s)
      ≤ ∫ p in openSq 1 z c s, ((Iio 0).indicator (fun _ => (1:ℝ)) p.2 + w p.2) := by
  have := hS z c s hu ((Finset.range (k + 1)).image fun j : ℕ => (j:ℤ))
  rw [Finset.sum_image (by simp)] at this
  simp only [Int.cast_natCast] at this
  exact this

/-- The main estimate when only the bottom and left segments can carry mass. -/
theorem F_le_of_corner (hS : LocalS) (hC : LocalC) (hk : 3 ≤ k) (z : ℝ × ℝ) (c s : ℝ)
    (hu : c ^ 2 + s ^ 2 = 1) (htop : side k (top k) (openSq 1 z c s) = 0)
    (hrgt : side k (rgt k) (openSq 1 z c s) = 0) : F k (openSq 1 z c s) ≤ 1 := by
  set Q := openSq 1 z c s with hQ
  have hQm : MeasurableSet Q := openSq_measurable z c s
  have hvol : volume Q = 1 := openSq_volume z c s hu
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simp [hvol]⟩
  have hbox : MeasurableSet (box (k:ℝ)) := measurableSet_Icc.prod measurableSet_Icc
  have wabs : ∀ x, |w x| ≤ 1 := fun x =>
    abs_le_one_of _ (w_bounds x).1 (le_trans (w_bounds x).2.1 (by norm_num))
  have iw1 : Integrable (fun p : ℝ × ℝ => w p.1) (volume.restrict Q) :=
    integrable_of_bounded _ _ (w_meas.comp measurable_fst) 1 fun p => wabs _
  have iw2 : Integrable (fun p : ℝ × ℝ => w p.2) (volume.restrict Q) :=
    integrable_of_bounded _ _ (w_meas.comp measurable_snd) 1 fun p => wabs _
  have irho : Integrable ((box (k:ℝ)).indicator (rho k)) (volume.restrict Q) := by
    refine integrable_of_bounded _ _ ((rho_meas k).indicator hbox) 3 fun p => ?_
    by_cases hm : p ∈ box (k:ℝ)
    · rw [indicator_of_mem hm, abs_le]
      have := rho_nonneg k (by omega) p
      have h1 := (w_bounds p.1).1; have h2 := (w_bounds (k - p.1)).1
      have h3 := (w_bounds p.2).1; have h4 := (w_bounds (k - p.2)).1
      exact ⟨by linarith, by unfold rho; linarith⟩
    · rw [indicator_of_notMem hm]; simp
  have harea : area k Q = ∫ p in Q, (box (k:ℝ)).indicator (rho k) p := by
    unfold area; rw [setIntegral_indicator hbox]
  have hone : (∫ _ in Q, (1:ℝ)) = 1 := by
    rw [setIntegral_const, Measure.real, hvol]; simp
  -- any `g ≤ 1 - ρ·1_box` has `∫ g ≤ 1 - area`
  have key : ∀ g : ℝ × ℝ → ℝ, Integrable g (volume.restrict Q) →
      (∀ p, g p + (box (k:ℝ)).indicator (rho k) p ≤ 1) → ∫ p in Q, g p ≤ 1 - area k Q := by
    intro g ig hg
    have := integral_mono (ig.add irho) (integrable_const (1:ℝ)) hg
    simp only [Pi.add_apply] at this
    rw [integral_add ig irho, hone, ← harea] at this
    linarith
  have rho_le : ∀ p ∈ box (k:ℝ), rho k p ≤ 1 - w p.1 - w p.2 := by
    intro p _
    have h2 := (w_bounds (k - p.1)).1; have h4 := (w_bounds (k - p.2)).1
    unfold rho; linarith
  -- the bottom segments are part of (S) / (C), and so are the left ones
  have hb : side k bot Q ≤ ∑ j ∈ Finset.range (k + 1),
      S (if j = 0 then lamc else lam) (fun t => ((j:ℝ), t)) Q := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : j = 0
    · simp [dens, h0]; rfl
    rw [if_neg h0]
    exact S_mono_dens _ (by unfold bot; fun_prop) Q hQm _ _ (dens_meas k j) lam_meas
      (dens_abs k j) lam_abs (fun t => (dens_bounds k j t).2.1)
  have hl : side k lft Q ≤ ∑ j ∈ Finset.range (k + 1),
      S (if j = 0 then lamc else lam) (fun t => (t, (j:ℝ))) Q := by
    refine Finset.sum_le_sum fun j _ => ?_
    by_cases h0 : j = 0
    · simp [dens, h0]; rfl
    rw [if_neg h0]
    exact S_mono_dens _ (by unfold lft; fun_prop) Q hQm _ _ (dens_meas k j) lam_meas
      (dens_abs k j) lam_abs (fun t => (dens_bounds k j t).2.1)
  have hb0 := side_nonneg k bot Q
  have hl0 := side_nonneg k lft Q
  unfold F
  rw [htop, hrgt]
  rcases hb0.lt_or_eq with hbpos | hbzero
  swap
  rcases hl0.lt_or_eq with hlpos | hlzero
  swap
  · -- no segment at all
    have := key (fun _ => 0) (integrable_const _) (fun p => by
      by_cases hm : p ∈ box (k:ℝ)
      · rw [indicator_of_mem hm]
        linarith [rho_le p hm, (w_bounds p.1).1, (w_bounds p.2).1]
      · rw [indicator_of_notMem hm]; norm_num)
    rw [integral_zero] at this
    linarith
  · -- only left segments: (S) with the coordinates exchanged, i.e. on the transposed square
    have hswap : openSq 1 (z.2, z.1) s c = Prod.swap ⁻¹' Q := by
      ext p
      have h1 : uc (z.2, z.1) s c p = uc z c s p.swap := by
        simp only [uc, Prod.fst_swap, Prod.snd_swap]; ring
      have h2 : vc (z.2, z.1) s c p = -vc z c s p.swap := by
        simp only [vc, Prod.fst_swap, Prod.snd_swap]; ring
      simp only [hQ, openSq, mem_preimage, mem_setOf_eq, h1, h2, abs_neg]
    have hS' := localS_nat k hS (z.2, z.1) s c (by rw [add_comm]; exact hu)
    rw [hswap] at hS'
    have hle : side k lft Q ≤ ∑ j ∈ Finset.range (k + 1), S lam (bot j) (Prod.swap ⁻¹' Q) := by
      refine Finset.sum_le_sum fun j _ => ?_
      change S (dens k j) (lft j) Q ≤ S lam (lft j) Q
      exact S_mono_dens _ (by unfold lft; fun_prop) Q hQm _ _ (dens_meas k j) lam_meas
        (dens_abs k j) lam_abs (fun t => (dens_bounds k j t).2.1)
    have hflip : (∫ p in Prod.swap ⁻¹' Q, ((Iio 0).indicator (fun _ => (1:ℝ)) p.2 + w p.2))
        = ∫ p in Q, ((Iio 0).indicator (fun _ => (1:ℝ)) p.1 + w p.1) := by
      have := (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
        (ν := (volume : Measure ℝ))).setIntegral_preimage_emb
        MeasurableEquiv.prodComm.measurableEmbedding
        (fun p : ℝ × ℝ => (Iio 0).indicator (fun _ => (1:ℝ)) p.1 + w p.1) Q
      simpa [← Measure.volume_eq_prod] using this
    rw [hflip] at hS'
    have := key (fun p => (Iio 0).indicator (fun _ => (1:ℝ)) p.1 + w p.1)
      (Integrable.add ((integrable_const (1:ℝ)).indicator (measurable_fst measurableSet_Iio)) iw1)
      (fun p => by
        by_cases hm : p ∈ box (k:ℝ)
        · rw [indicator_of_mem hm, indicator_of_notMem (by simpa using hm.1.1)]
          linarith [rho_le p hm, (w_bounds p.2).1]
        · rw [indicator_of_notMem hm, add_zero, indicator_apply]
          split_ifs with h
          · rw [(w_bounds p.1).2.2.1 (lt_trans (mem_Iio.1 h) (by norm_num : (0:ℝ) < 1/4))]; norm_num
          · linarith [(w_bounds p.1).2.1])
    linarith
  rcases hl0.lt_or_eq with hlpos | hlzero
  swap
  · -- only bottom segments: (S)
    have hS' := localS_nat k hS z c s hu
    rw [← hQ] at hS'
    have hle : side k bot Q ≤ ∑ j ∈ Finset.range (k + 1), S lam (bot j) Q := by
      refine Finset.sum_le_sum fun j _ => ?_
      exact S_mono_dens _ (by unfold bot; fun_prop) Q hQm _ _ (dens_meas k j) lam_meas
        (dens_abs k j) lam_abs (fun t => (dens_bounds k j t).2.1)
    have := key (fun p => (Iio 0).indicator (fun _ => (1:ℝ)) p.2 + w p.2)
      (Integrable.add ((integrable_const (1:ℝ)).indicator (measurable_snd measurableSet_Iio)) iw2)
      (fun p => by
        by_cases hm : p ∈ box (k:ℝ)
        · rw [indicator_of_mem hm, indicator_of_notMem (by simpa using hm.2.1)]
          linarith [rho_le p hm, (w_bounds p.1).1]
        · rw [indicator_of_notMem hm, add_zero, indicator_apply]
          split_ifs with h
          · rw [(w_bounds p.2).2.2.1 (lt_trans (mem_Iio.1 h) (by norm_num : (0:ℝ) < 1/4))]; norm_num
          · linarith [(w_bounds p.2).2.1])
    linarith
  · -- both: (C)
    have hC' := hC z c s hu (Finset.range (k + 1)) (Finset.range (k + 1))
    simp only [← hQ] at hC'
    have hC'' := hC' (lt_of_lt_of_le hbpos hb) (lt_of_lt_of_le hlpos hl)
    have iG : Integrable G (volume.restrict Q) := by
      refine integrable_of_bounded _ _ ?_ 2 fun p => ?_
      · exact Measurable.ite ((measurableSet_le measurable_const measurable_fst).inter
          (measurableSet_le measurable_const measurable_snd))
          ((w_meas.comp measurable_fst).add (w_meas.comp measurable_snd)) measurable_const
      · unfold G; split
        · exact (abs_add_le _ _).trans (by linarith [wabs p.1, wabs p.2])
        · norm_num
    have := key G iG (fun p => by
      unfold G
      by_cases hm : p ∈ box (k:ℝ)
      · rw [indicator_of_mem hm]
        have := rho_le p hm
        split_ifs
        · linarith
        · exact absurd (show 0 ≤ p.1 ∧ 0 ≤ p.2 from ⟨hm.1.1, hm.2.1⟩) ‹_›
      · rw [indicator_of_notMem hm, add_zero]
        split_ifs
        · have h1 := (w_bounds p.1).2.1; have h2 := (w_bounds p.2).2.1
          linarith
        · exact le_rfl)
    linarith

/-- Every open unit square has `F ≤ 1`. -/
theorem F_le_one (hS : LocalS) (hC : LocalC) (hk : 3 ≤ k) (z : ℝ × ℝ) (c s : ℝ)
    (hu : c ^ 2 + s ^ 2 = 1) : F k (openSq 1 z c s) ≤ 1 := by
  have hk' : (3:ℝ) ≤ k := by exact_mod_cast hk
  -- opposite sides cannot both be met
  have opp : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
      (side k (top k) (openSq 1 z c s) = 0 ∨ side k bot (openSq 1 z c s) = 0) ∧
      (side k (rgt k) (openSq 1 z c s) = 0 ∨ side k lft (openSq 1 z c s) = 0) := by
    intro z c s hu
    constructor
    · rcases (side_nonneg k (top k) (openSq 1 z c s)).lt_or_eq with h1 | h1
      swap; · exact .inl h1.symm
      rcases (side_nonneg k bot (openSq 1 z c s)).lt_or_eq with h2 | h2
      swap; · exact .inr h2.symm
      obtain ⟨_, _, t, _, t34, m⟩ := side_pos k h1
      obtain ⟨_, _, u, _, u34, m'⟩ := side_pos k h2
      have d := openSq_diam hu m m'
      simp only [top, bot] at d
      nlinarith
    · rcases (side_nonneg k (rgt k) (openSq 1 z c s)).lt_or_eq with h1 | h1
      swap; · exact .inl h1.symm
      rcases (side_nonneg k lft (openSq 1 z c s)).lt_or_eq with h2 | h2
      swap; · exact .inr h2.symm
      obtain ⟨_, _, t, _, t34, m⟩ := side_pos k h1
      obtain ⟨_, _, u, _, u34, m'⟩ := side_pos k h2
      have d := openSq_diam' hu m m'
      simp only [rgt, lft] at d
      nlinarith
  -- reflect so that the top side carries nothing
  have step1 : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
      side k (top k) (openSq 1 z c s) = 0 → F k (openSq 1 z c s) ≤ 1 := by
    intro z c s hu htop
    rcases (opp z c s hu).2 with hr | hl
    · exact F_le_of_corner k hS hC hk z c s hu htop hr
    have hu' : c ^ 2 + (-s) ^ 2 = 1 := by rw [neg_sq]; exact hu
    rw [← F_rx k, rx_openSq]
    refine F_le_of_corner k hS hC hk _ _ _ hu' ?_ ?_
    · rw [← rx_openSq, side_reflect k (rx k) (top k) (top k) _
        (fun j hj t => by simp only [rx, top, Nat.cast_sub hj])]
      exact htop
    · rw [← rx_openSq, side_swap k (rx k) (rgt k) lft _
        (fun j t => by simp only [rx, rgt, lft, sub_sub_cancel])]
      exact hl
  rcases (opp z c s hu).1 with ht | hb
  · exact step1 z c s hu ht
  rw [← F_ry k, ry_openSq]
  refine step1 _ _ _ (by rw [neg_sq]; exact hu) ?_
  rw [← ry_openSq, side_swap k (ry k) (top k) bot _
    (fun j t => by simp only [ry, top, bot, sub_sub_cancel])]
  exact hb

/-! ### The measure and its total -/

noncomputable def segMeas (j : ℕ) (e : ℝ → ℝ × ℝ) : Measure (ℝ × ℝ) :=
  ((volume.restrict (Ioo (0:ℝ) 1)).withDensity fun t => ENNReal.ofReal (dens k j t)).map e

noncomputable def mu : Measure (ℝ × ℝ) :=
  volume.withDensity (fun p => ENNReal.ofReal ((box (k:ℝ)).indicator (rho k) p)) +
  ∑ j ∈ Finset.range (k + 1),
    (segMeas k j (bot j) + segMeas k j (top k j) + segMeas k j (lft j) + segMeas k j (rgt k j))

theorem segMeas_apply (j : ℕ) (e : ℝ → ℝ × ℝ) (he : Measurable e) (Q : Set (ℝ × ℝ))
    (hQ : MeasurableSet Q) : segMeas k j e Q = ENNReal.ofReal (S (dens k j) e Q) := by
  unfold segMeas S
  rw [Measure.map_apply he hQ, withDensity_apply _ (he hQ), integral_indicator (he hQ),
    ofReal_integral_eq_lintegral_ofReal]
  · exact integrable_of_bounded _ _ (dens_meas k j) 1 (dens_abs k j)
  · exact Filter.Eventually.of_forall fun t => (dens_bounds k j t).1

theorem mu_apply (hk : 2 ≤ k) (Q : Set (ℝ × ℝ)) (hQ : MeasurableSet Q) (hfin : volume Q ≠ ⊤) :
    mu k Q = ENNReal.ofReal (F k Q) := by
  have hbox : MeasurableSet (box (k:ℝ)) := measurableSet_Icc.prod measurableSet_Icc
  have : IsFiniteMeasure (volume.restrict Q) := ⟨by simpa using hfin.lt_top⟩
  have nonneg : ∀ p, 0 ≤ (box (k:ℝ)).indicator (rho k) p := fun p =>
    indicator_nonneg (fun q _ => rho_nonneg k hk q) p
  have irho : Integrable ((box (k:ℝ)).indicator (rho k)) (volume.restrict Q) := by
    refine integrable_of_bounded _ _ ((rho_meas k).indicator hbox) 1 fun p => ?_
    rw [abs_of_nonneg (nonneg p)]
    by_cases hm : p ∈ box (k:ℝ)
    · rw [indicator_of_mem hm]
      have h1 := (w_bounds p.1).1; have h2 := (w_bounds (k - p.1)).1
      have h3 := (w_bounds p.2).1; have h4 := (w_bounds (k - p.2)).1
      unfold rho; linarith
    · rw [indicator_of_notMem hm]; norm_num
  have harea : area k Q = ∫ p in Q, (box (k:ℝ)).indicator (rho k) p := by
    unfold area; rw [setIntegral_indicator hbox]
  have a0 : 0 ≤ area k Q := by rw [harea]; exact integral_nonneg nonneg
  have h1 : (volume.withDensity fun p => ENNReal.ofReal ((box (k:ℝ)).indicator (rho k) p)) Q
      = ENNReal.ofReal (area k Q) := by
    rw [withDensity_apply _ hQ, harea,
      ofReal_integral_eq_lintegral_ofReal irho (Filter.Eventually.of_forall nonneg)]
  have m1 : ∀ j, Measurable (bot j) := fun j => by unfold bot; fun_prop
  have m2 : ∀ j, Measurable (top k j) := fun j => by unfold top; fun_prop
  have m3 : ∀ j, Measurable (lft j) := fun j => by unfold lft; fun_prop
  have m4 : ∀ j, Measurable (rgt k j) := fun j => by unfold rgt; fun_prop
  unfold mu F side
  rw [Measure.add_apply, h1, FunLike.coe_sum, Finset.sum_apply]
  simp only [Measure.add_apply, segMeas_apply k _ _ (m1 _) Q hQ, segMeas_apply k _ _ (m2 _) Q hQ,
    segMeas_apply k _ _ (m3 _) Q hQ, segMeas_apply k _ _ (m4 _) Q hQ]
  have p : ∀ (j : ℕ) (e : ℝ → ℝ × ℝ), 0 ≤ S (dens k j) e Q := fun j e => S_nonneg k j e Q
  have q : ∀ (f : ℕ → ℝ), (∀ j, 0 ≤ f j) →
      ∑ j ∈ Finset.range (k+1), ENNReal.ofReal (f j)
        = ENNReal.ofReal (∑ j ∈ Finset.range (k+1), f j) := fun f hf =>
    (ENNReal.ofReal_sum_of_nonneg fun j _ => hf j).symm
  have n : ∀ (e : ℕ → ℝ → ℝ × ℝ), 0 ≤ ∑ j ∈ Finset.range (k+1), S (dens k j) (e j) Q :=
    fun e => Finset.sum_nonneg fun j _ => p j (e j)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib,
    q _ (fun j => p j _), q _ (fun j => p j _), q _ (fun j => p j _), q _ (fun j => p j _),
    ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg a0 (n bot)) (n (top k))) (n lft))
      (n (rgt k)),
    ENNReal.ofReal_add (add_nonneg (add_nonneg a0 (n bot)) (n (top k))) (n lft),
    ENNReal.ofReal_add (add_nonneg a0 (n bot)) (n (top k)),
    ENNReal.ofReal_add a0 (n bot)]
  ring

theorem integral_step (a b x : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    ∫ t in Ioo (0:ℝ) 1, (Ico a b).indicator (fun _ => x) t = (b - a) * x := by
  rw [← integral_Ioc_eq_integral_Ioo, integral_indicator_const _ measurableSet_Ico,
    measureReal_restrict_apply measurableSet_Ico]
  have : volume.real (Ico a b ∩ Ioc (0:ℝ) 1) = volume.real (Ico a b) := by
    refine measureReal_congr ?_
    have h1 : (Ico a b ∩ Ioc (0:ℝ) 1 : Set ℝ) =ᵐ[volume] (Ioo a b ∩ Ioo 0 1 : Set ℝ) :=
      Ioo_ae_eq_Ico.symm.inter Ioo_ae_eq_Ioc.symm
    rw [inter_eq_self_of_subset_left (Ioo_subset_Ioo ha hb)] at h1
    exact h1.trans Ioo_ae_eq_Ico
  rw [this, Real.volume_real_Ico_of_le hab, smul_eq_mul]

theorem integral_first (x : ℝ) :
    ∫ t in Ioo (0:ℝ) 1, (Iio (1/4)).indicator (fun _ => x) t = 1/4 * x := by
  have : ∫ t in Ioo (0:ℝ) 1, (Iio (1/4)).indicator (fun _ => x) t
      = ∫ t in Ioo (0:ℝ) 1, (Ico 0 (1/4)).indicator (fun _ => x) t := by
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht => ?_
    simp only [indicator_apply, mem_Iio, mem_Ico, ht.1.le, true_and]
  rw [this, integral_step 0 (1/4) x le_rfl (by norm_num) (by norm_num), sub_zero]

theorem step_int (a b x : ℝ) :
    Integrable ((Ico a b).indicator (fun _ => x)) (volume.restrict (Ioo (0:ℝ) 1)) :=
  (integrable_const x).indicator measurableSet_Ico

theorem iio_int (a x : ℝ) :
    Integrable ((Iio a).indicator (fun _ => x)) (volume.restrict (Ioo (0:ℝ) 1)) :=
  (integrable_const x).indicator measurableSet_Iio

theorem int_lam : ∫ t in Ioo (0:ℝ) 1, lam t = 315/1000 := by
  unfold lam
  refine (integral_add ((iio_int _ _).add (step_int _ _ _)) (step_int _ _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (iio_int _ _) (step_int _ _ _), integral_first,
    integral_step, integral_step] <;> norm_num

theorem int_lamc : ∫ t in Ioo (0:ℝ) 1, lamc t = 285/1000 := by
  unfold lamc
  refine (integral_add ((iio_int _ _).add (step_int _ _ _)) (step_int _ _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (iio_int _ _) (step_int _ _ _), integral_first,
    integral_step, integral_step] <;> norm_num

theorem int_w : ∫ t in Ioo (0:ℝ) 1, w t = 315/1000 := by
  unfold w
  refine (integral_add ((step_int _ _ _).add (step_int _ _ _)) (step_int _ _ _)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (step_int _ _ _) (step_int _ _ _), integral_step, integral_step,
    integral_step] <;> norm_num

theorem int_w_long (hk : 1 ≤ k) : ∫ x in Icc (0:ℝ) k, w x = 315/1000 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  rw [← int_w]
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Icc
    (Ioo_subset_Icc_self.trans (Icc_subset_Icc le_rfl hk')) fun x hx => ?_
  have h0 := hx.1.1
  rcases h0.lt_or_eq with h | h
  · exact (w_bounds x).2.2.2 (not_lt.1 fun h1 => hx.2 ⟨h, h1⟩)
  · exact (w_bounds x).2.2.1 (by rw [← h]; norm_num)

theorem int_w_refl (hk : 1 ≤ k) : ∫ x in Icc (0:ℝ) k, w (k - x) = 315/1000 := by
  rw [← int_w_long k hk]
  have := (sub_mp k).setIntegral_preimage_emb (sub_emb k) w (Icc (0:ℝ) k)
  rwa [show (fun x : ℝ => (k:ℝ) - x) ⁻¹' Icc (0:ℝ) k = Icc (0:ℝ) k by
    ext x; exact sub_Icc k x] at this

theorem area_box (hk : 1 ≤ k) : area k (box k) = (k:ℝ) ^ 2 - 126/100 * k := by
  unfold area
  rw [inter_self]
  have : IsFiniteMeasure (volume.restrict (Icc (0:ℝ) k)) := ⟨by simp⟩
  have hb : (volume.restrict (box (k:ℝ)))
      = (volume.restrict (Icc (0:ℝ) k)).prod (volume.restrict (Icc (0:ℝ) k)) := by
    rw [box, Measure.volume_eq_prod, Measure.prod_restrict]
  rw [hb]
  set ν := volume.restrict (Icc (0:ℝ) k) with hν
  have wabs : ∀ x, |w x| ≤ 1 := fun x =>
    abs_le_one_of _ (w_bounds x).1 (le_trans (w_bounds x).2.1 (by norm_num))
  have i1 : Integrable (fun p : ℝ × ℝ => w p.1) (ν.prod ν) :=
    integrable_of_bounded _ _ (w_meas.comp measurable_fst) 1 fun p => wabs _
  have i2 : Integrable (fun p : ℝ × ℝ => w (k - p.1)) (ν.prod ν) :=
    integrable_of_bounded _ _ (w_meas.comp (measurable_const.sub measurable_fst)) 1 fun p => wabs _
  have i3 : Integrable (fun p : ℝ × ℝ => w p.2) (ν.prod ν) :=
    integrable_of_bounded _ _ (w_meas.comp measurable_snd) 1 fun p => wabs _
  have i4 : Integrable (fun p : ℝ × ℝ => w (k - p.2)) (ν.prod ν) :=
    integrable_of_bounded _ _ (w_meas.comp (measurable_const.sub measurable_snd)) 1 fun p => wabs _
  have len : ν.real univ = k := by
    rw [hν, measureReal_restrict_apply_univ, Real.volume_real_Icc_of_le (by positivity), sub_zero]
  have j1 : Integrable (fun p : ℝ × ℝ => 1 - w p.1) (ν.prod ν) := (integrable_const 1).sub i1
  have j2 : Integrable (fun p : ℝ × ℝ => 1 - w p.1 - w (k - p.1)) (ν.prod ν) := j1.sub i2
  have j3 : Integrable (fun p : ℝ × ℝ => 1 - w p.1 - w (k - p.1) - w p.2) (ν.prod ν) := j2.sub i3
  have e : ∫ p, rho k p ∂(ν.prod ν) = (∫ _, (1:ℝ) ∂(ν.prod ν)) - (∫ p, w p.1 ∂(ν.prod ν))
      - (∫ p, w (k - p.1) ∂(ν.prod ν)) - (∫ p, w p.2 ∂(ν.prod ν))
      - (∫ p, w (k - p.2) ∂(ν.prod ν)) := by
    unfold rho
    rw [integral_sub j3 i4, integral_sub j2 i3, integral_sub j1 i2,
      integral_sub (integrable_const 1) i1]
  rw [e, integral_fun_fst w, integral_fun_fst (fun x => w (k - x)), integral_fun_snd w,
    integral_fun_snd (fun x => w (k - x)), int_w_long k hk, int_w_refl k hk, len]
  have : (ν.prod ν).real univ = (k:ℝ) * k := by
    rw [← univ_prod_univ, measureReal_prod_prod, len]
  rw [integral_const, this]
  simp only [smul_eq_mul]
  ring

theorem side_box (hk : 2 ≤ k) (e : ℕ → ℝ → ℝ × ℝ)
    (he : ∀ j ≤ k, ∀ t ∈ Ioo (0:ℝ) 1, e j t ∈ box (k:ℝ)) :
    side k e (box k) = 315/1000 * k + 255/1000 := by
  have h : ∀ j ∈ Finset.range (k+1), S (dens k j) (e j) (box k)
      = if j = 0 ∨ j = k then (285:ℝ)/1000 else 315/1000 := by
    intro j hj
    have hj : j ≤ k := Finset.mem_range_succ_iff.1 hj
    have : S (dens k j) (e j) (box k) = ∫ t in Ioo (0:ℝ) 1, dens k j t :=
      setIntegral_congr_fun measurableSet_Ioo fun t ht =>
        indicator_of_mem (show t ∈ e j ⁻¹' box (k:ℝ) from he j hj t ht) _
    rw [this]; unfold dens; split
    · exact int_lamc
    · exact int_lam
  unfold side
  rw [Finset.sum_congr rfl h]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  rw [Finset.sum_range_succ, Finset.sum_range_succ']
  have : ∀ i ∈ Finset.range n, (if i + 1 = 0 ∨ i + 1 = n + 1 then (285:ℝ)/1000 else 315/1000)
      = 315/1000 := by
    intro i hi
    have := Finset.mem_range.1 hi
    rw [if_neg (by omega)]
  rw [Finset.sum_congr rfl this]
  simp only [true_or, or_true, if_true, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  push_cast; ring

/-- The total mass is `k² + 1.02`. -/
theorem F_box (hk : 2 ≤ k) : F k (box k) = (k:ℝ) ^ 2 + 102/100 := by
  have I : ∀ (j : ℕ), j ≤ k → (j:ℝ) ∈ Icc (0:ℝ) k := fun j hj =>
    ⟨Nat.cast_nonneg _, by exact_mod_cast hj⟩
  have T : ∀ t ∈ Ioo (0:ℝ) 1, t ∈ Icc (0:ℝ) k := fun t ht =>
    ⟨ht.1.le, ht.2.le.trans (by exact_mod_cast (by omega : 1 ≤ k))⟩
  unfold F
  rw [area_box k (by omega),
    side_box k hk bot (fun j hj t ht => ⟨I j hj, T t ht⟩),
    side_box k hk (top k) (fun j hj t ht => ⟨I j hj, (sub_Icc k t).2 (T t ht)⟩),
    side_box k hk lft (fun j hj t ht => ⟨T t ht, I j hj⟩),
    side_box k hk (rgt k) (fun j hj t ht => ⟨(sub_Icc k t).2 (T t ht), I j hj⟩)]
  ring

/-! ### The theorem -/

/-- **`k² + 1` closed unit squares cannot cover a square of side greater than `k ≥ 3`**,
assuming the two local inequalities (S) and (C). -/
theorem not_covers (hS : LocalS) (hC : LocalC) (hk : 3 ≤ k) (L : ℝ) (hL : (k:ℝ) < L) :
    ¬ Covers (k * k + 1) (box L) := by
  refine weight_principle (mu k) k L (k * k + 1) (by exact_mod_cast (by omega : 0 < k)) hL
    (fun z c s hu => ?_) ?_
  · rw [mu_apply k (by omega) _ (openSq_measurable z c s) (by rw [openSq_volume z c s hu]; simp)]
    exact ENNReal.ofReal_le_one.2 (F_le_one k hS hC hk z c s hu)
  · have hbox : MeasurableSet (box (k:ℝ)) := measurableSet_Icc.prod measurableSet_Icc
    rw [mu_apply k (by omega) _ hbox (by
      rw [box, Measure.volume_eq_prod, Measure.prod_prod]; simp [ENNReal.mul_eq_top]),
      F_box k (by omega), ← ENNReal.ofReal_natCast,
      ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    push_cast; nlinarith

/-- `S(k² + 1) = k` for `k ≥ 3`, assuming (S) and (C). -/
theorem S_sq_add_one (hS : LocalS) (hC : LocalC) (hk : 3 ≤ k) :
    IsGreatest {L : ℝ | Covers (k * k + 1) (box L)} k := by
  refine ⟨?_, fun L hL => le_of_not_gt fun h => not_covers k hS hC hk L h hL⟩
  obtain ⟨P, hP⟩ := covers_grid k (by omega)
  refine ⟨fun i => if h : i.val < k * k then P ⟨i.val, h⟩ else ⟨(0, 0), 1, 0, by norm_num⟩,
    fun p hp => ?_⟩
  obtain ⟨i, hi⟩ := mem_iUnion.1 (hP hp)
  refine mem_iUnion.2 ⟨⟨i.val, by omega⟩, ?_⟩
  have h : i.val < k * k := i.isLt
  simpa [h] using hi

end SquareCover.Gen
