/-
  The weight principle with a tolerance at the corners.

  If a measure gives mass `≤ 1` to every open unit square that misses the four corner patches
  `[0,2]²`, …, and mass `≤ 1 + ε` to every other open unit square, then a cover of `[0,L]²`,
  `L > k`, by `N` unit squares forces `μ [0,k]² ≤ N + (N + 49 - k²) ε`: only that many squares can
  meet the patches.  (`k²` and the interior squares never pay the tolerance.)
-/
import SquareCover.Principle
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

namespace SquareCover.Layer

open MeasureTheory Set

/-! ### An open unit square has area 1 -/

/-- The rotation part of the frame `(c, s)`. -/
noncomputable def rot (c s : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  Matrix.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) !![c, s; -s, c]

theorem rot_apply (c s : ℝ) (p : ℝ × ℝ) : rot c s p = (c * p.1 + s * p.2, -s * p.1 + c * p.2) := by
  rw [rot, Matrix.toLin_finTwoProd_apply]

theorem rot_det {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) : LinearMap.det (rot c s) = 1 := by
  rw [rot, LinearMap.det_toLin, Matrix.det_fin_two_of]; linear_combination h

theorem volume_openSq (z : ℝ × ℝ) {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) :
    volume (openSq 1 z c s) = 1 := by
  have e : openSq 1 z c s = (fun p => p + -z) ⁻¹'
      (rot c s ⁻¹' (Ioo (-(1 / 2) : ℝ) (1 / 2) ×ˢ Ioo (-(1 / 2) : ℝ) (1 / 2))) := by
    ext p
    simp only [openSq, mem_ofPred_eq, mem_preimage, rot_apply, mem_prod, mem_Ioo, abs_lt, uc, vc,
      Prod.fst_add, Prod.snd_add, Prod.fst_neg, Prod.snd_neg]
    constructor <;> rintro ⟨⟨a, b⟩, d, e⟩ <;> refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith
  have : (volume : Measure (ℝ × ℝ)).IsAddHaarMeasure := by
    rw [Measure.volume_eq_prod]; infer_instance
  rw [e, measure_preimage_add_right,
    Measure.addHaar_preimage_linearMap volume (by rw [rot_det h]; norm_num), rot_det h,
    Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo]
  norm_num

/-! ### Squares that meet a corner patch -/

/-- `x`, or `k - x`. -/
def refl (σ : Bool) (k x : ℝ) : ℝ := bif σ then k - x else x

/-- The four corner patches: `[0,2]²` and its mirror images in `[0,k]²`. -/
def patches (k : ℝ) : Set (ℝ × ℝ) :=
  {p | ∃ σ τ : Bool, refl σ k p.1 ∈ Icc (0 : ℝ) 2 ∧ refl τ k p.2 ∈ Icc (0 : ℝ) 2}

/-- The four corner squares of side `7/2`. -/
def big (k : ℝ) : Set (ℝ × ℝ) :=
  ⋃ σ : Bool, ⋃ τ : Bool, {p | refl σ k p.1 ∈ Icc (0 : ℝ) (7 / 2) ∧ refl τ k p.2 ∈ Icc (0 : ℝ) (7 / 2)}

/-- Two points of an open unit square are at distance `< √2`. -/
theorem dist_lt {z : ℝ × ℝ} {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {p q : ℝ × ℝ}
    (hp : p ∈ openSq 1 z c s) (hq : q ∈ openSq 1 z c s) :
    (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 < 2 := by
  obtain ⟨h1, h2⟩ := hp
  obtain ⟨h3, h4⟩ := hq
  rw [abs_lt] at h1 h2 h3 h4
  have e : (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2
      = (uc z c s p - uc z c s q) ^ 2 + (vc z c s p - vc z c s q) ^ 2 := by
    unfold uc vc
    linear_combination (-((p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2)) * h
  rw [e]
  have a : (uc z c s p - uc z c s q) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]; constructor <;> linarith [h1.1, h1.2, h3.1, h3.2]
  have b : (vc z c s p - vc z c s q) ^ 2 < 1 := by
    rw [sq_lt_one_iff_abs_lt_one, abs_lt]; constructor <;> linarith [h2.1, h2.2, h4.1, h4.2]
  linarith

theorem near_big {z : ℝ × ℝ} {c s k : ℝ} (h : c ^ 2 + s ^ 2 = 1) {p q : ℝ × ℝ}
    (hp : p ∈ openSq 1 z c s) (hq : q ∈ openSq 1 z c s) (hP : p ∈ patches k) (hq0 : q ∈ box k) :
    q ∈ big k := by
  obtain ⟨σ, τ, ⟨a1, a2⟩, b1, b2⟩ := hP
  have d := dist_lt h hp hq
  have d1 : |p.1 - q.1| < 3 / 2 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p.2 - q.2)]) (by norm_num)
  have d2 : |p.2 - q.2| < 3 / 2 := abs_lt_of_sq_lt_sq (by nlinarith [sq_nonneg (p.1 - q.1)]) (by norm_num)
  rw [abs_lt] at d1 d2
  obtain ⟨⟨q1, q2⟩, q3, q4⟩ := hq0
  refine mem_iUnion.2 ⟨σ, mem_iUnion.2 ⟨τ, ?_, ?_⟩⟩
  · cases σ <;> simp only [refl, Bool.cond_true, Bool.cond_false, mem_Icc] at a1 a2 ⊢ <;>
      constructor <;> linarith [d1.1, d1.2]
  · cases τ <;> simp only [refl, Bool.cond_true, Bool.cond_false, mem_Icc] at b1 b2 ⊢ <;>
      constructor <;> linarith [d2.1, d2.2]

theorem refl_Icc (σ : Bool) (k a : ℝ) :
    ∃ u v : ℝ, v - u = a ∧ {x : ℝ | refl σ k x ∈ Icc (0 : ℝ) a} = Icc u v := by
  cases σ
  · exact ⟨0, a, by ring, by ext x; simp [refl]⟩
  · refine ⟨k - a, k, by ring, ?_⟩
    ext x; simp only [refl, Bool.cond_true, mem_ofPred_eq, mem_Icc]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

theorem volume_big (k : ℝ) : volume (big k) ≤ 49 := by
  have one : ∀ σ τ : Bool, volume {p : ℝ × ℝ | refl σ k p.1 ∈ Icc (0 : ℝ) (7 / 2) ∧
      refl τ k p.2 ∈ Icc (0 : ℝ) (7 / 2)} = ENNReal.ofReal (49 / 4) := by
    intro σ τ
    obtain ⟨u, v, e1, e2⟩ := refl_Icc σ k (7 / 2)
    obtain ⟨u', v', e3, e4⟩ := refl_Icc τ k (7 / 2)
    have : {p : ℝ × ℝ | refl σ k p.1 ∈ Icc (0 : ℝ) (7 / 2) ∧ refl τ k p.2 ∈ Icc (0 : ℝ) (7 / 2)}
        = Icc u v ×ˢ Icc u' v' := by rw [← e2, ← e4]; rfl
    rw [this, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, e1, e3,
      ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  calc volume (big k) ≤ ∑ σ : Bool, volume (⋃ τ : Bool, {p : ℝ × ℝ | refl σ k p.1 ∈ Icc (0 : ℝ) (7 / 2) ∧
        refl τ k p.2 ∈ Icc (0 : ℝ) (7 / 2)}) := measure_iUnion_fintype_le _ _
    _ ≤ ∑ σ : Bool, ∑ τ : Bool, volume {p : ℝ × ℝ | refl σ k p.1 ∈ Icc (0 : ℝ) (7 / 2) ∧
        refl τ k p.2 ∈ Icc (0 : ℝ) (7 / 2)} :=
        Finset.sum_le_sum fun σ _ => measure_iUnion_fintype_le _ _
    _ = 49 := by
        simp only [one, Fintype.sum_bool]
        rw [← ENNReal.ofReal_add, ← ENNReal.ofReal_add] <;> norm_num

/-- **Counting.** In a cover of `[0,k]²` by `N` open unit squares at most `N + 49 - k²` of them
meet the corner patches. -/
theorem count_patches (k N : ℕ) (P : Fin N → Placement)
    (hc : box (k : ℝ) ⊆ ⋃ i, openSq 1 (P i).z (P i).c (P i).s) (M : Finset (Fin N))
    (hM : ∀ i ∈ M, ¬ Disjoint (openSq 1 (P i).z (P i).c (P i).s) (patches k)) :
    M.card + k ^ 2 ≤ N + 49 := by
  classical
  have hsub : box (k : ℝ) ⊆ big k ∪ ⋃ i ∈ Mᶜ, openSq 1 (P i).z (P i).c (P i).s := by
    intro q hq
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hc hq)
    by_cases h : i ∈ M
    · obtain ⟨p, h1, h2⟩ := not_disjoint_iff.1 (hM i h)
      exact .inl (near_big (P i).unit h1 hi h2 hq)
    · exact .inr (mem_iUnion₂.2 ⟨i, Finset.mem_compl.2 h, hi⟩)
  have hbox : volume (box (k : ℝ)) = (k ^ 2 : ℕ) := by
    rw [box, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_natCast]
    push_cast; ring
  have h : ((k ^ 2 : ℕ) : ENNReal) ≤ 49 + (Mᶜ.card : ENNReal) := by
    calc ((k ^ 2 : ℕ) : ENNReal) = volume (box (k : ℝ)) := hbox.symm
      _ ≤ volume (big k) + volume (⋃ i ∈ Mᶜ, openSq 1 (P i).z (P i).c (P i).s) :=
          (measure_mono hsub).trans (measure_union_le _ _)
      _ ≤ 49 + ∑ i ∈ Mᶜ, volume (openSq 1 (P i).z (P i).c (P i).s) :=
          add_le_add (volume_big k) (measure_biUnion_finset_le _ _)
      _ = 49 + (Mᶜ.card : ENNReal) := by simp [volume_openSq _ (P _).unit]
  have h' : k ^ 2 ≤ 49 + Mᶜ.card := by exact_mod_cast h
  have hcard := Finset.card_add_card_compl M
  rw [Fintype.card_fin] at hcard
  omega

/-- **Weight principle with corner tolerance.** -/
theorem tolerant_principle (μ : Measure (ℝ × ℝ)) (k N m : ℕ) (L : ℝ) (ε : ENNReal)
    (hk : 0 < k) (hkL : (k : ℝ) < L) (hm : N + 49 ≤ m + k ^ 2)
    (hside : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 →
      Disjoint (openSq 1 z c s) (patches k) → μ (openSq 1 z c s) ≤ 1)
    (hcorner : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1 + ε)
    (htot : (N : ENNReal) + m * ε < μ (box k)) : ¬ Covers N (box L) := by
  classical
  rintro ⟨P, hP⟩
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hL : 0 < L := hk0.trans hkL
  set r : ℝ := k / L with hr
  have hr0 : 0 < r := div_pos hk0 hL
  have hr1 : r < 1 := (div_lt_one hL).2 hkL
  let P' : Fin N → Placement := fun i =>
    ⟨(r * (P i).z.1, r * (P i).z.2), (P i).c, (P i).s, (P i).unit⟩
  have hsub : box (k : ℝ) ⊆ ⋃ i, openSq 1 (P' i).z (P' i).c (P' i).s := by
    intro p hp
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hp
    have hkr : k / r = L := by rw [hr]; field_simp
    have hq : (p.1 / r, p.2 / r) ∈ box L :=
      ⟨⟨div_nonneg h1 hr0.le, (div_le_div_of_nonneg_right h2 hr0.le).trans hkr.le⟩,
        ⟨div_nonneg h3 hr0.le, (div_le_div_of_nonneg_right h4 hr0.le).trans hkr.le⟩⟩
    obtain ⟨i, a, b⟩ := mem_iUnion.1 (hP hq)
    refine mem_iUnion.2 ⟨i, ?_, ?_⟩
    · have hu : uc (P' i).z (P' i).c (P' i).s p
          = r * uc (P i).z (P i).c (P i).s (p.1 / r, p.2 / r) := by
        simp only [P', uc]; field_simp
      rw [hu, abs_mul, abs_of_pos hr0]
      calc r * _ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left a hr0.le
        _ < 1 / 2 := by linarith
    · have hv : vc (P' i).z (P' i).c (P' i).s p
          = r * vc (P i).z (P i).c (P i).s (p.1 / r, p.2 / r) := by
        simp only [P', vc]; field_simp
      rw [hv, abs_mul, abs_of_pos hr0]
      calc r * _ ≤ r * (1 / 2) := mul_le_mul_of_nonneg_left b hr0.le
        _ < 1 / 2 := by linarith
  set M : Finset (Fin N) := Finset.univ.filter fun i =>
    ¬ Disjoint (openSq 1 (P' i).z (P' i).c (P' i).s) (patches k) with hMdef
  have hcount := count_patches k N P' hsub M fun i hi => (Finset.mem_filter.1 hi).2
  have hMm : (M.card : ENNReal) ≤ m := by
    have : M.card ≤ m := by omega
    exact_mod_cast this
  have h1 : μ (box k) ≤ N + m * ε := by
    calc μ (box k) ≤ ∑ i, μ (openSq 1 (P' i).z (P' i).c (P' i).s) :=
          (measure_mono hsub).trans (measure_iUnion_fintype_le μ _)
      _ ≤ ∑ i, (1 + if i ∈ M then ε else 0) := by
          refine Finset.sum_le_sum fun i _ => ?_
          by_cases h : i ∈ M
          · rw [ite_eq_left h]; exact hcorner _ _ _ (P' i).unit
          · rw [ite_eq_right h, add_zero]
            refine hside _ _ _ (P' i).unit ?_
            by_contra hd
            exact h (Finset.mem_filter.2 ⟨Finset.mem_univ i, hd⟩)
      _ = N + M.card * ε := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_mem]; simp
      _ ≤ N + m * ε := by gcongr
  exact absurd (h1.trans_lt htot) (lt_irrefl _)

/-! ### A square that misses the patches sees at most one side -/

theorem convex_mem {z : ℝ × ℝ} {c s : ℝ} {p q : ℝ × ℝ} (hp : p ∈ openSq 1 z c s)
    (hq : q ∈ openSq 1 z c s) {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (p.1 + t * (q.1 - p.1), p.2 + t * (q.2 - p.2)) ∈ openSq 1 z c s := by
  obtain ⟨a, b⟩ := hp
  obtain ⟨d, e⟩ := hq
  rw [abs_lt] at a b d e
  have key : ∀ x y : ℝ, -(1 / 2) < x → x < 1 / 2 → -(1 / 2) < y → y < 1 / 2 →
      |(1 - t) * x + t * y| < 1 / 2 := by
    intro x y h1x h2x h1y h2y
    rw [abs_lt]
    rcases h0.eq_or_lt with h | h
    · subst h; constructor <;> linarith
    · have h1' : 0 ≤ 1 - t := by linarith
      constructor <;> nlinarith
  constructor
  · have := key _ _ a.1 a.2 d.1 d.2
    convert this using 2; unfold uc; ring
  · have := key _ _ b.1 b.2 e.1 e.2
    convert this using 2; unfold vc; ring

theorem chord_long {x y α β : ℝ} (x0 : 1 / 2 < x) (y0 : 1 / 2 < y) (α0 : 0 ≤ α) (β0 : 0 ≤ β)
    (h : (x + y + α + β) / 2 < x * y - α * β) (d : (x + β) ^ 2 + (y + α) ^ 2 < 2) : False := by
  have ab := mul_nonneg α0 β0
  have xb : 0 ≤ x * β := mul_nonneg (by linarith) β0
  have ya : 0 ≤ y * α := mul_nonneg (by linarith) α0
  have e5 : (x + y) / 2 < x * y := by linarith
  have e6 : x ^ 2 + y ^ 2 < 2 := by
    have : (x + β) ^ 2 + (y + α) ^ 2 = x ^ 2 + y ^ 2 + 2 * (x * β) + 2 * (y * α) + β ^ 2 + α ^ 2 := by
      ring
    linarith [sq_nonneg α, sq_nonneg β]
  have e7 : 2 < x + y := by
    by_contra hc
    have h1 : 0 ≤ (x + y) * (2 - (x + y)) := mul_nonneg (by linarith) (by linarith)
    have h2 := sq_nonneg (x - y)
    have h3 : (x - y) ^ 2 = (x + y) ^ 2 - 4 * (x * y) := by ring
    have h4 : (x + y) * (2 - (x + y)) = 2 * (x + y) - (x + y) ^ 2 := by ring
    linarith
  have h1 : 0 < (x + y - 2) * (x + y + 2) := mul_pos (by linarith) (by linarith)
  have h2 : (x + y - 2) * (x + y + 2) + (x - y) ^ 2 = 2 * (x ^ 2 + y ^ 2) - 4 := by ring
  linarith [sq_nonneg (x - y)]

/-- If an open unit square contains a point at height `≤ 3/2` above the bottom side and a point
within `3/2` of the left side (both in the first quadrant), it meets `[0,2]²`. -/
theorem no_two_sides {z : ℝ × ℝ} {c s : ℝ} (h : c ^ 2 + s ^ 2 = 1) {p q : ℝ × ℝ}
    (hp : p ∈ openSq 1 z c s) (hq : q ∈ openSq 1 z c s)
    (p1 : 0 ≤ p.1) (p2 : 0 ≤ p.2) (p3 : p.2 ≤ 3 / 2)
    (q1 : 0 ≤ q.1) (q2 : 0 ≤ q.2) (q3 : q.1 ≤ 3 / 2) :
    ∃ r ∈ openSq 1 z c s, r.1 ∈ Icc (0 : ℝ) 2 ∧ r.2 ∈ Icc (0 : ℝ) 2 := by
  by_cases hp4 : p.1 ≤ 2
  · exact ⟨p, hp, ⟨p1, hp4⟩, p2, by linarith⟩
  by_cases hq4 : q.2 ≤ 2
  · exact ⟨q, hq, ⟨q1, by linarith⟩, q2, hq4⟩
  push Not at hp4 hq4
  have d := dist_lt h hp hq
  set S : ℝ := (p.1 - p.2) + (q.2 - q.1) with hS
  have hS0 : 0 < S := by rw [hS]; linarith
  set t : ℝ := (p.1 - p.2) / S with ht
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hS0.le
  have ht1 : t ≤ 1 := (div_le_one hS0).2 (by rw [hS]; linarith)
  have htS : t * S = p.1 - p.2 := by rw [ht]; field_simp
  have eq : p.1 + t * (q.1 - p.1) = p.2 + t * (q.2 - p.2) := by
    have : t * ((p.1 - p.2) + (q.2 - q.1)) = p.1 - p.2 := by rw [← hS]; exact htS
    linarith
  have nn : 0 ≤ p.1 + t * (q.1 - p.1) := by nlinarith
  have up : p.1 + t * (q.1 - p.1) ≤ 2 := by
    by_contra hcon
    push Not at hcon
    -- with x = p.1 - 3/2, y = q.2 - 3/2: x y ≥ (x + y) / 2, so x + y ≥ 2 and the distance is ≥ √2
    have e1 : (p.1 + t * (q.1 - p.1)) * S = p.1 * q.2 - p.2 * q.1 := by
      have : (p.1 + t * (q.1 - p.1)) * S = p.1 * S + (t * S) * (q.1 - p.1) := by ring
      rw [this, htS, hS]; ring
    have e2 : 2 * S < p.1 * q.2 - p.2 * q.1 := by
      rw [← e1]; exact mul_lt_mul_of_pos_right hcon hS0
    set x : ℝ := p.1 - 3 / 2 with hx
    set y : ℝ := q.2 - 3 / 2 with hy
    set α : ℝ := 3 / 2 - p.2 with hα
    set β : ℝ := 3 / 2 - q.1 with hβ
    have x0 : 1 / 2 < x := by rw [hx]; linarith
    have y0 : 1 / 2 < y := by rw [hy]; linarith
    have α0 : 0 ≤ α := by rw [hα]; linarith
    have β0 : 0 ≤ β := by rw [hβ]; linarith
    have e3 : (x + y + α + β) / 2 < x * y - α * β := by
      have : x * y - α * β - (x + y + α + β) / 2 = p.1 * q.2 - p.2 * q.1 - 2 * S := by
        rw [hx, hy, hα, hβ, hS]; ring
      linarith
    have e4 : (x + β) ^ 2 + (y + α) ^ 2 < 2 := by
      have : (x + β) ^ 2 + (y + α) ^ 2 = (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 := by
        rw [hx, hy, hα, hβ]; ring
      linarith
    exact chord_long x0 y0 α0 β0 e3 e4
  exact ⟨_, convex_mem hp hq ht0 ht1, ⟨nn, up⟩, by dsimp only; rw [← eq]; exact nn,
    by dsimp only; rw [← eq]; exact up⟩

end SquareCover.Layer
