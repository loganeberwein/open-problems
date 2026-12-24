/- The inequality system of S. Sriswasdi, arXiv:2609.15876 (Sections 5 and 6), evaluated at k = 5.

`k²+1` unit squares are supposed to cover the square of side `k+ε`.  `nd` of them meet two
sides of the target, `ns` meet exactly one side, and `nc` corners are served by at least two
squares of the first kind.  The counting inequalities are

  (P)  4(k+ε) ≤ 2(4−nc) + 2√2·nc + √2·ns
  (G)  2(k+1)(k+ε) ≤ 2·nd + (3/2)√2·ns + 2√2·(n − nd − ns)

with `nc ≤ 4` and `4 + nc ≤ nd`, and the area bound says that the one-sided squares, meeting
the perimeter in lengths `β`, stick out by at least `√(β²−1)/2` each, while at most
`n − (k+ε)²` area is available for that. -/
import Mathlib

namespace SquareCover.Sriswasdi

/-- `0 < a + b√2`, decided in the integers. -/
def posR2 (a b : ℤ) : Bool :=
  (decide (0 < a) && decide (0 ≤ b)) || (decide (0 ≤ a) && decide (0 < b)) ||
  (decide (0 < a) && decide (b < 0) && decide (2 * b ^ 2 < a ^ 2)) ||
  (decide (a < 0) && decide (0 < b) && decide (a ^ 2 < 2 * b ^ 2))

theorem posR2_sound (a b : ℤ) (h : posR2 a b = true) : 0 < (a : ℝ) + b * √2 := by
  have h2 : (√2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h0 : (0 : ℝ) < √2 := by positivity
  simp only [posR2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ((⟨ha, hb⟩ | ⟨ha, hb⟩) | ⟨⟨ha, hb⟩, hab⟩) | ⟨⟨ha, hb⟩, hab⟩
  · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (0 : ℝ) ≤ b := by exact_mod_cast hb
    positivity
  · have ha' : (0 : ℝ) ≤ a := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    positivity
  · have ha' : (0 : ℝ) < a := by exact_mod_cast ha
    have hb' : (b : ℝ) < 0 := by exact_mod_cast hb
    have hab' : 2 * (b : ℝ) ^ 2 < (a : ℝ) ^ 2 := by exact_mod_cast hab
    have hlt : (-(b : ℝ) * √2) ^ 2 < (a : ℝ) ^ 2 := by rw [mul_pow, h2]; linarith
    have := abs_lt_of_sq_lt_sq hlt ha'.le
    have := (le_abs_self _).trans_lt this
    linarith
  · have ha' : (a : ℝ) < 0 := by exact_mod_cast ha
    have hb' : (0 : ℝ) < b := by exact_mod_cast hb
    have hab' : (a : ℝ) ^ 2 < 2 * (b : ℝ) ^ 2 := by exact_mod_cast hab
    have hlt : (-(a : ℝ)) ^ 2 < ((b : ℝ) * √2) ^ 2 := by rw [mul_pow, h2, neg_sq]; linarith
    have := abs_lt_of_sq_lt_sq hlt (by positivity)
    have := (le_abs_self _).trans_lt this
    linarith

/-- The combinatorial constraints at `ε = 0`, with strict inequalities as in the source.
(G) is multiplied by 2. -/
def feasible (k n nc nd ns : ℕ) : Bool :=
  decide (nc ≤ 4) && decide (4 + nc ≤ nd) && decide (nd + ns ≤ n) &&
  posR2 (2 * (4 - (nc : ℤ)) - 4 * k) (2 * nc + ns) &&
  posR2 (4 * nd - 4 * k * (k + 1)) (3 * ns + 4 * ((n : ℤ) - nd - ns))

theorem feasible_sound (k n nc nd ns : ℕ) (h : feasible k n nc nd ns = true) :
    nc ≤ 4 ∧ 4 + nc ≤ nd ∧ nd + ns ≤ n ∧
    (4 * k : ℝ) < 2 * (4 - nc) + 2 * √2 * nc + √2 * ns ∧
    (2 * k * (k + 1) : ℝ) < 2 * nd + 3 / 2 * √2 * ns + 2 * √2 * (n - nd - ns) := by
  simp only [feasible, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, hP⟩, hG⟩ := h
  have P := posR2_sound _ _ hP
  have G := posR2_sound _ _ hG
  push_cast at P G
  exact ⟨h1, h2, h3, by linarith, by linarith⟩

/-- **The configuration at `k = 5`**: no doubly served corner, 4 corner squares, 12 one-sided
squares and therefore `26 − 16 = 10` interior squares satisfies the counting constraints. -/
theorem config5_feasible : feasible 5 26 0 4 12 = true := by decide

/-- Its counts are `4·2 + 12·1 = 20` on the perimeter and `4·2 + 12·2 + 10·2√2 > 60` on the
grid; each term is within the source's per-square bound (`√2`, `(3/2)√2`, `2√2`). -/
theorem config5_counts :
    (4 * 2 + 12 * 1 : ℝ) = 20 ∧ (60 : ℝ) < 4 * 2 + 12 * 2 + 10 * (2 * √2) ∧
    (1 : ℝ) ≤ √2 ∧ (2 : ℝ) ≤ 3 / 2 * √2 := by
  have h : (1.4 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  exact ⟨by norm_num, by linarith, by linarith, by linarith⟩

/-- For `k = 4` the same constraints force `nc = 0`, `nd = 4`, `ns = 6`, as in the source. -/
theorem forced4 : ∀ nc < 5, ∀ nd < 18, ∀ ns < 18,
    feasible 4 17 nc nd ns = true → nc = 0 ∧ nd = 4 ∧ ns = 6 := by
  have h : ((List.range 5).all fun nc => (List.range 18).all fun nd => (List.range 18).all fun ns =>
      !feasible 4 17 nc nd ns || (nc == 0 && nd == 4 && ns == 6)) = true := by decide +kernel
  intro nc hc nd hd ns hs hf
  have h' := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 h nc (List.mem_range.2 hc))
    nd (List.mem_range.2 hd)) ns (List.mem_range.2 hs)
  simpa [hf, and_assoc] using h'

/-- For `k = 5` they only give `ns ≤ 14`, and `ns = 14` is attained. -/
theorem bound5 : (∀ nc < 5, ∀ nd < 27, ∀ ns < 27, feasible 5 26 nc nd ns = true → ns ≤ 14) ∧
    feasible 5 26 0 4 14 = true := by decide +kernel

/-- **All of the source's inequalities hold together at `k = 5`** for every `0 < ε ≤ 1/100`:
(P), (G), and the area bound, with one-sided squares meeting the perimeter in lengths
`β ∈ (1, √2]`. -/
theorem all_inequalities5 (ε : ℝ) (hε : 0 < ε) (hε' : ε ≤ 1 / 100) :
    ∃ β : Fin 12 → ℝ, (∀ i, 1 < β i ∧ β i ≤ √2) ∧
      4 * (5 + ε) ≤ 2 * (4 - 0) + 2 * √2 * 0 + √2 * 12 ∧
      4 * (5 + ε) ≤ 4 * 2 + ∑ i, β i ∧
      2 * (5 + 1) * (5 + ε) ≤ 2 * 4 + 3 / 2 * √2 * 12 + 2 * √2 * (26 - 4 - 12) ∧
      ∑ i, √(β i ^ 2 - 1) / 2 ≤ 26 - (5 + ε) ^ 2 := by
  have h : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  refine ⟨fun _ => 1 + ε / 3, fun _ => ⟨by linarith, by linarith⟩, by linarith, ?_,
    by linarith, ?_⟩
  · rw [Fin.sum_const, nsmul_eq_mul]; push_cast; linarith
  · have hr : √((1 + ε / 3) ^ 2 - 1) ≤ 0.09 := by
      rw [Real.sqrt_le_left (by norm_num)]; nlinarith
    rw [Fin.sum_const, nsmul_eq_mul]
    push_cast
    nlinarith

/-- **The area step at `k = 4`.** Six one-sided squares meeting the perimeter in lengths
`β ∈ [1, √2]` that add up to more than `8` have more than the available area `17 - 16 = 1`
outside, with the source's bound `√(β² - 1) / 2` for each. -/
theorem area4 (β : Fin 6 → ℝ) (h : ∀ i, 1 ≤ β i ∧ β i ≤ √2) (hs : 8 < ∑ i, β i) :
    1 < ∑ i, √(β i ^ 2 - 1) / 2 := by
  have r2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have l : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have one : ∀ i, (β i - 1) * (√2 + 1) / 2 ≤ √(β i ^ 2 - 1) / 2 := by
    intro i
    obtain ⟨a, b⟩ := h i
    refine div_le_div_of_nonneg_right (Real.le_sqrt_of_sq_le ?_) (by norm_num)
    have key : (β i - 1) * (√2 + 1) ^ 2 ≤ β i + 1 := by
      nlinarith [mul_nonneg (sub_nonneg.2 b) (show (0:ℝ) ≤ 2 + 2 * √2 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left key (sub_nonneg.2 a)]
  have tot := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => one i
  have e : ∑ i, (β i - 1) * (√2 + 1) / 2 = (∑ i, β i - 6) * (√2 + 1) / 2 := by
    rw [← Finset.sum_div, ← Finset.sum_mul, Finset.sum_sub_distrib]
    simp
  rw [e] at tot
  nlinarith

/-- A square turned by 45° and centred at `(a, b)` meets each of the two axis-parallel lines
through its centre in a segment of length `√2`, so it counts `2√2` on the grid. -/
theorem diamond_chords (a b : ℝ) :
    MeasureTheory.volume {x : ℝ | |x - a| + |b - b| < √2 / 2} = ENNReal.ofReal √2 ∧
    MeasureTheory.volume {y : ℝ | |a - a| + |y - b| < √2 / 2} = ENNReal.ofReal √2 := by
  have key : ∀ c : ℝ, {x : ℝ | |x - c| < √2 / 2} = Set.Ioo (c - √2 / 2) (c + √2 / 2) := by
    intro c; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_Ioo, abs_sub_lt_iff]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  constructor <;>
  · simp only [sub_self, abs_zero, add_zero, zero_add, key, Real.volume_Ioo]
    ring_nf

/-- The grid term outgrows the grid length: for every `k ≥ 5` the configuration with 4 corner
squares and `4k − 8` one-sided squares satisfies (G). -/
theorem grid_fails_to_exclude (k : ℕ) (hk : 5 ≤ k) :
    (2 * k * (k + 1) : ℝ) < 2 * 4 + 3 / 2 * √2 * (4 * k - 8) +
      2 * √2 * ((k : ℝ) ^ 2 + 1 - 4 - (4 * k - 8)) := by
  have h : (1.414 : ℝ) < √2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hk' : (5 : ℝ) ≤ k := by exact_mod_cast hk
  have hpos : (0 : ℝ) ≤ (k : ℝ) ^ 2 - k - 1 := by nlinarith
  have hmono := mul_le_mul_of_nonneg_right h.le (show (0 : ℝ) ≤ 2 * ((k : ℝ) ^ 2 - k - 1) by linarith)
  nlinarith

end SquareCover.Sriswasdi
