/-
  A gain confined to one corner is impossible: a measure that is at most area away from the corner
  `[0, r]²`, `r < 1`, and gives every open unit square at most `1`, gives `[0, k]²` at most `k²`.
-/
import SquareCover.Family

namespace SquareCover

open MeasureTheory Set

theorem openSq_axis (a b : ℝ) :
    openSq 1 (a, b) 1 0 = Ioo (a - 1/2) (a + 1/2) ×ˢ Ioo (b - 1/2) (b + 1/2) := by
  ext p
  simp only [openSq, uc, vc, mem_ofPred_eq, mem_prod, mem_Ioo, abs_lt]
  constructor
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  · rintro ⟨⟨a, b⟩, c, d⟩
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

theorem corner_no_gain (k : ℕ) (hk : 1 ≤ k) (r : ℝ) (hr : r < 1) (μ : Measure (ℝ × ℝ))
    (unit : ∀ (z : ℝ × ℝ) (c s : ℝ), c ^ 2 + s ^ 2 = 1 → μ (openSq 1 z c s) ≤ 1)
    (away : μ.restrict (box k \ box r) ≤ volume.restrict (box k \ box r)) :
    μ (box k) ≤ (k : ENNReal) ^ 2 := by
  have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
  -- the shift
  set δ : ℝ := min ((1 - r)/2) (min (1/2) (ε / (2 * k))) with hδ
  have hδ0 : 0 < δ := by
    have : (0:ℝ) < ε := by exact_mod_cast hε
    exact lt_min (by linarith) (lt_min (by norm_num) (by positivity))
  have hδr : δ ≤ (1 - r)/2 := min_le_left _ _
  have hδh : δ ≤ 1/2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδε : δ ≤ ε / (2 * k) := le_trans (min_le_right _ _) (min_le_right _ _)
  set c : ℕ → ℝ := fun i => i + 1/2 - δ with hc
  set Sq : ℕ × ℕ → Set (ℝ × ℝ) := fun ij => openSq 1 (c ij.1, c ij.2) 1 0 with hsq
  set I := Finset.range k ×ˢ Finset.range k with hI
  set U := ⋃ ij ∈ I, Sq ij with hU
  have hUm : MeasurableSet U :=
    I.measurableSet_biUnion fun ij _ => Gen.openSq_measurable _ _ _
  have hUμ : μ U ≤ (k : ENNReal) ^ 2 := by
    refine le_trans (measure_biUnion_finset_le I Sq) ?_
    refine le_trans (Finset.sum_le_sum fun ij _ => unit _ 1 0 (by norm_num)) ?_
    rw [Finset.sum_const, hI, Finset.card_product, Finset.card_range, nsmul_eq_mul, mul_one, sq]
    push_cast
    exact le_of_eq (by ring)
  -- what the squares miss lies away from the corner and has small area
  set L : Set ℝ := {x | ∃ i : ℕ, x = i + 1 - δ} with hL
  set strip : Set (ℝ × ℝ) := (Icc ((k:ℝ) - δ) k ×ˢ Icc (0:ℝ) k) ∪ (Icc (0:ℝ) k ×ˢ Icc ((k:ℝ) - δ) k)
    with hstrip
  set lines : Set (ℝ × ℝ) := (L ×ˢ univ) ∪ (univ ×ˢ L) with hlines
  have cover1 : ∀ x : ℝ, 0 ≤ x → x < k - δ → x ∉ L →
      ∃ i ∈ Finset.range k, x ∈ Ioo (c i - 1/2) (c i + 1/2) := by
    intro x h0 h1 h2
    refine ⟨⌊x + δ⌋₊, ?_, ?_⟩
    · rw [Finset.mem_range, Nat.floor_lt (by linarith)]
      linarith
    have f1 := Nat.floor_le (show 0 ≤ x + δ by linarith)
    have f2 := Nat.lt_floor_add_one (x + δ)
    have ne : x ≠ (⌊x + δ⌋₊ : ℝ) - δ := by
      intro e
      rcases Nat.eq_zero_or_pos ⌊x + δ⌋₊ with z | z
      · rw [z, Nat.cast_zero] at e
        linarith
      · refine h2 ⟨⌊x + δ⌋₊ - 1, ?_⟩
        rw [Nat.cast_sub z]
        push_cast
        linarith
    have lt : (⌊x + δ⌋₊ : ℝ) - δ < x := lt_of_le_of_ne (by linarith) (Ne.symm ne)
    simp only [hc]
    exact ⟨by linarith, by linarith⟩
  have missed : box k \ U ⊆ (box k \ box r) ∩ (strip ∪ lines) := by
    rintro p ⟨pk, pU⟩
    have inU : ∀ i ∈ Finset.range k, ∀ j ∈ Finset.range k,
        p.1 ∈ Ioo (c i - 1/2) (c i + 1/2) → p.2 ∈ Ioo (c j - 1/2) (c j + 1/2) → p ∈ U := by
      intro i hi j hj h1 h2
      refine mem_iUnion₂.2 ⟨(i, j), Finset.mem_product.2 ⟨hi, hj⟩, ?_⟩
      simp only [hsq, openSq_axis]
      exact ⟨h1, h2⟩
    refine ⟨⟨pk, fun pr => ?_⟩, ?_⟩
    · have zero : (0:ℕ) ∈ Finset.range k := Finset.mem_range.2 hk
      have near : ∀ x : ℝ, 0 ≤ x → x ≤ r → x ∈ Ioo (c 0 - 1/2) (c 0 + 1/2) := by
        intro x h0 h1
        simp only [hc, Nat.cast_zero]
        exact ⟨by linarith, by linarith⟩
      exact pU (inU 0 zero 0 zero (near _ pr.1.1 pr.1.2) (near _ pr.2.1 pr.2.2))
    · by_contra h
      rw [mem_union, not_or] at h
      obtain ⟨hs, hl⟩ := h
      have x1 : p.1 < k - δ := by
        by_contra hh
        exact hs (Or.inl ⟨⟨not_lt.1 hh, pk.1.2⟩, pk.2.1, pk.2.2⟩)
      have x2 : p.2 < k - δ := by
        by_contra hh
        exact hs (Or.inr ⟨⟨pk.1.1, pk.1.2⟩, not_lt.1 hh, pk.2.2⟩)
      obtain ⟨i, hi, mi⟩ := cover1 p.1 pk.1.1 x1 fun m => hl (Or.inl ⟨m, mem_univ _⟩)
      obtain ⟨j, hj, mj⟩ := cover1 p.2 pk.2.1 x2 fun m => hl (Or.inr ⟨mem_univ _, m⟩)
      exact pU (inU i hi j hj mi mj)
  have Lc : L.Countable := by
    have : L = range fun i : ℕ => (i:ℝ) + 1 - δ := by
      ext x
      exact ⟨fun ⟨i, h⟩ => ⟨i, h.symm⟩, fun ⟨i, h⟩ => ⟨i, h.symm⟩⟩
    rw [this]
    exact countable_range _
  have vlines : volume lines = 0 := by
    have L0 : volume L = 0 := Lc.measure_zero _
    refine measure_union_null ?_ ?_
    · rw [Measure.volume_eq_prod, Measure.prod_prod, L0, zero_mul]
    · rw [Measure.volume_eq_prod, Measure.prod_prod, L0, mul_zero]
  have vstrip : volume strip ≤ ε := by
    have e1 : volume (Icc ((k:ℝ) - δ) k) = ENNReal.ofReal δ := by
      rw [Real.volume_Icc]; congr 1; ring
    have e2 : volume (Icc (0:ℝ) k) = ENNReal.ofReal k := by
      rw [Real.volume_Icc, sub_zero]
    have h : ENNReal.ofReal δ * ENNReal.ofReal k + ENNReal.ofReal k * ENNReal.ofReal δ ≤ ε := by
      rw [← ENNReal.ofReal_mul hδ0.le, ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_coe_nnreal]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [le_div_iff₀ (by positivity)] at hδε
      nlinarith
    refine le_trans (measure_union_le _ _) (le_trans (le_of_eq ?_) h)
    rw [Measure.volume_eq_prod, Measure.prod_prod, Measure.prod_prod, e1, e2]
  have hm : μ (box k \ U) ≤ ε := by
    have m1 : μ (box k \ U) ≤ μ.restrict (box k \ box r) (strip ∪ lines) := by
      refine le_trans (measure_mono missed) ?_
      rw [inter_comm]
      exact Measure.le_restrict_apply _ _
    have hb : MeasurableSet (box k \ box r) :=
      (measurableSet_Icc.prod measurableSet_Icc).diff (measurableSet_Icc.prod measurableSet_Icc)
    refine le_trans m1 (le_trans (Measure.le_iff'.1 away _) ?_)
    refine le_trans (Measure.restrict_apply_le _ _) (le_trans (measure_union_le _ _) ?_)
    rw [vlines, add_zero]
    exact vstrip
  calc μ (box k) ≤ μ (U ∪ (box k \ U)) := measure_mono (by rw [union_diff_self]; exact subset_union_right)
    _ ≤ μ U + μ (box k \ U) := measure_union_le _ _
    _ ≤ (k : ENNReal) ^ 2 + ε := add_le_add hUμ hm

end SquareCover
