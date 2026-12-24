import Hypergraph5.GreedyTables
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# The truncated greedy recursion

`r 0 = 1`, `r (k+1) t = 1 - ∫₀ᵗ (r k u) ^ 12 du`, and `∫₀¹ (r 5 t) ^ 16 dt > 1/8`.
The functions are polynomials; the lower bound is proved by rational step functions.
-/

namespace Hypergraph.Greedy

open intervalIntegral

noncomputable def r : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | k + 1 => fun t => 1 - ∫ u in (0:ℝ)..t, r k u ^ 12

theorem r_continuous : ∀ k, Continuous (r k)
  | 0 => by unfold r; exact continuous_const
  | k + 1 => by
    unfold r
    have h : Continuous fun u => r k u ^ 12 := (r_continuous k).pow 12
    exact continuous_const.sub (continuous_primitive (fun a b => h.intervalIntegrable a b) 0)

theorem r_mem : ∀ k, ∀ t ∈ Set.Icc (0:ℝ) 1, 0 ≤ r k t ∧ r k t ≤ 1
  | 0 => fun t _ => by simp [r]
  | k + 1 => fun t ht => by
    have h : Continuous fun u => r k u ^ 12 := (r_continuous k).pow 12
    have hsub : ∀ u ∈ Set.Icc (0:ℝ) t, 0 ≤ r k u ^ 12 ∧ r k u ^ 12 ≤ 1 := by
      intro u hu
      have := r_mem k u ⟨hu.1, hu.2.trans ht.2⟩
      exact ⟨pow_nonneg this.1 _, pow_le_one₀ this.1 this.2⟩
    have h0 : 0 ≤ ∫ u in (0:ℝ)..t, r k u ^ 12 :=
      integral_nonneg ht.1 fun u hu => (hsub u hu).1
    have h1 : ∫ u in (0:ℝ)..t, r k u ^ 12 ≤ ∫ _ in (0:ℝ)..t, (1:ℝ) :=
      integral_mono_on ht.1 (h.intervalIntegrable _ _) intervalIntegrable_const
        fun u hu => (hsub u hu).2
    rw [integral_const, smul_eq_mul, mul_one, sub_zero] at h1
    have h2 := ht.2
    unfold r
    constructor <;> linarith

/-! ## Rational step functions -/

def tables : ℕ → List ℕ × List ℕ
  | 0 => (List.replicate N S, List.replicate N S)
  | k + 1 => (scanL (fun x => up x 12) S N 0 (tables k).2,
      scanU (fun x => dn x 12) S N 0 (tables k).1)

set_option maxRecDepth 100000 in
theorem certificate : N * S < 8 * ((tables 5).1.map fun x => dn x 16).sum := by
  have h : (tables 5).1 = T5 := by
    simp only [tables]
    rw [zero_eq, step1, step2, step3, step4, step5]
  rw [h]
  exact T5_cert

theorem S_pos : (0:ℝ) < S := by norm_num [S]
theorem N_pos : (0:ℝ) < N := by norm_num [N]

theorem le_up {x : ℕ} {y : ℝ} (hy : 0 ≤ y) (h : y ≤ x / S) : ∀ p, y ^ p ≤ up x p / S
  | 0 => by simp [up, S]
  | p + 1 => by
    have ih := le_up hy h p
    have hS := S_pos
    have hdiv : up x p * x ≤ up x (p + 1) * S := by
      have h1 := Nat.div_add_mod (up x p * x + (S - 1)) S
      have h2 := Nat.mod_lt (up x p * x + (S - 1)) (show 0 < S by decide)
      have hS1 : 1 ≤ S := by decide
      rw [up, mul_comm ((up x p * x + (S - 1)) / S) S]
      omega
    have hR : (up x p : ℝ) * x ≤ up x (p + 1) * S := by exact_mod_cast hdiv
    calc y ^ (p + 1) = y ^ p * y := pow_succ _ _
      _ ≤ (up x p / S) * (x / S) := mul_le_mul ih h hy (div_nonneg (Nat.cast_nonneg _) hS.le)
      _ = (up x p * x) / (S * S) := by ring
      _ ≤ (up x (p + 1) * S) / (S * S) := by gcongr
      _ = up x (p + 1) / S := by rw [mul_div_mul_right _ _ hS.ne']

theorem dn_le {x : ℕ} {y : ℝ} (h : (x:ℝ) / S ≤ y) : ∀ p, (dn x p : ℝ) / S ≤ y ^ p
  | 0 => by simp [dn, S]
  | p + 1 => by
    have ih := dn_le h p
    have hS := S_pos
    have hx : (0:ℝ) ≤ x / S := div_nonneg (Nat.cast_nonneg _) hS.le
    have hdiv : dn x (p + 1) * S ≤ dn x p * x := by
      rw [dn]; exact Nat.div_mul_le_self _ _
    have hR : (dn x (p + 1) : ℝ) * S ≤ dn x p * x := by exact_mod_cast hdiv
    calc (dn x (p + 1) : ℝ) / S = (dn x (p + 1) * S) / (S * S) := by
          rw [mul_div_mul_right _ _ hS.ne']
      _ ≤ (dn x p * x) / (S * S) := by gcongr
      _ = (dn x p / S) * (x / S) := by ring
      _ ≤ y ^ p * y := mul_le_mul ih h hx (pow_nonneg (hx.trans h) _)
      _ = y ^ (p + 1) := (pow_succ _ _).symm

theorem length_scanL (f s n) : ∀ a l, (scanL f s n a l).length = l.length
  | _, [] => rfl
  | a, u :: us => by simp [scanL, length_scanL f s n _ us]

theorem length_scanU (f s n) : ∀ a l, (scanU f s n a l).length = l.length
  | _, [] => rfl
  | a, u :: us => by simp [scanU, length_scanU f s n _ us]

theorem getD_scanL (f : ℕ → ℕ) (s n : ℕ) : ∀ (l : List ℕ) (a i : ℕ), i < l.length →
    (scanL f s n a l).getD i 0 = s - (a + (∑ j ∈ Finset.range (i + 1), f (l.getD j 0)) + (n - 1)) / n
  | [], _, _, h => by simp at h
  | u :: us, a, 0, _ => by simp [scanL]
  | u :: us, a, i + 1, h => by
    have ih := getD_scanL f s n us (a + f u) i (by simpa using h)
    rw [scanL, List.getD_cons_succ, ih, Finset.sum_range_succ' _ (i + 1)]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    congr 2
    omega

theorem getD_scanU (f : ℕ → ℕ) (s n : ℕ) : ∀ (l : List ℕ) (a i : ℕ), i < l.length →
    (scanU f s n a l).getD i 0 = s - (a + ∑ j ∈ Finset.range i, f (l.getD j 0)) / n
  | [], _, _, h => by simp at h
  | u :: us, a, 0, _ => by simp [scanU]
  | u :: us, a, i + 1, h => by
    have ih := getD_scanU f s n us (a + f u) i (by simpa using h)
    rw [scanU, List.getD_cons_succ, ih, Finset.sum_range_succ' _ i]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    congr 2
    omega

/-- the tables bound `r k` cell by cell -/
def Good (k : ℕ) (L U : List ℕ) : Prop :=
  L.length = N ∧ U.length = N ∧ ∀ i < N, ∀ t : ℝ, (i:ℝ) / N ≤ t → t ≤ (i + 1) / N →
    (L.getD i 0 : ℝ) / S ≤ r k t ∧ r k t ≤ (U.getD i 0 : ℝ) / S

theorem cell_le_one {i : ℕ} (hi : i < N) : ((i:ℝ) + 1) / N ≤ 1 := by
  rw [div_le_one N_pos]; exact_mod_cast hi

theorem good : ∀ k, Good k (tables k).1 (tables k).2
  | 0 => by
    refine ⟨by simp [tables], by simp [tables], fun i hi t _ _ => ?_⟩
    have h : (List.replicate N S).getD i 0 = S := by
      simp [List.getD_eq_getElem?_getD, hi]
    simp only [tables, h, r, div_self S_pos.ne', le_refl, and_self]
  | k + 1 => by
    obtain ⟨hL, hU, H⟩ := good k
    set L := (tables k).1 with hLdef
    set U := (tables k).2 with hUdef
    refine ⟨by simp [tables, ← hUdef, length_scanL, hU], by simp [tables, ← hLdef, length_scanU, hL],
      fun i hi t ht1 ht2 => ?_⟩
    have hN := N_pos
    have hS := S_pos
    have hcont : Continuous fun u => r k u ^ 12 := (r_continuous k).pow 12
    have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => r k u ^ 12) MeasureTheory.volume a b :=
      fun a b => hcont.intervalIntegrable a b
    have htab : ∀ j < N, ∀ u : ℝ, (j:ℝ) / N ≤ u → u ≤ (j + 1) / N →
        (dn (L.getD j 0) 12 : ℝ) / S ≤ r k u ^ 12 ∧ r k u ^ 12 ≤ (up (U.getD j 0) 12 : ℝ) / S := by
      intro j hj u h1 h2
      have hu : u ∈ Set.Icc (0:ℝ) 1 :=
        ⟨le_trans (by positivity) h1, h2.trans (cell_le_one hj)⟩
      exact ⟨dn_le (H j hj u h1 h2).1 12, le_up (r_mem k u hu).1 (H j hj u h1 h2).2 12⟩
    have hsplit : ∫ u in (0:ℝ)..t, r k u ^ 12 =
        (∑ j ∈ Finset.range i, ∫ u in ((j:ℕ):ℝ) / N..((j + 1 : ℕ):ℝ) / N, r k u ^ 12) +
          ∫ u in (i:ℝ) / N..t, r k u ^ 12 := by
      rw [sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ) / N) fun j _ => hint _ _]
      simp only [Nat.cast_zero, zero_div]
      rw [integral_add_adjacent_intervals (hint _ _) (hint _ _)]
    have hconst : ∀ a b c : ℝ, ∫ _ in a..b, c = (b - a) * c := fun a b c => by
      rw [integral_const, smul_eq_mul]
    have hwidth : ∀ j : ℕ, ((j + 1 : ℕ):ℝ) / N - (j:ℝ) / N = 1 / N := fun j => by
      push_cast; ring
    have hle : ∀ j : ℕ, (j:ℝ) / N ≤ ((j + 1 : ℕ):ℝ) / N := fun j => by
      gcongr; omega
    -- upper and lower bounds for the integral
    have hhi : ∫ u in (0:ℝ)..t, r k u ^ 12 ≤
        ((∑ j ∈ Finset.range (i + 1), up (U.getD j 0) 12 : ℕ) : ℝ) / (N * S) := by
      have hlast : ∫ u in (i:ℝ) / N..t, r k u ^ 12 ≤ 1 / N * ((up (U.getD i 0) 12 : ℝ) / S) := by
        refine (integral_mono_on ht1 (hint _ _) intervalIntegrable_const fun u hu =>
          (htab i hi u hu.1 (hu.2.trans ht2)).2).trans ?_
        rw [hconst]
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h : ((i:ℝ) + 1) / N = i / N + 1 / N := by ring
        linarith
      have hsum : (∑ j ∈ Finset.range i, ∫ u in ((j:ℕ):ℝ) / N..((j + 1 : ℕ):ℝ) / N, r k u ^ 12) ≤
          ∑ j ∈ Finset.range i, 1 / N * ((up (U.getD j 0) 12 : ℝ) / S) := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j < N := (Finset.mem_range.1 hj).trans hi
        refine (integral_mono_on (hle j) (hint _ _) intervalIntegrable_const fun u hu =>
          (htab j hjN u hu.1 (by simpa only [Nat.cast_add, Nat.cast_one] using hu.2)).2).trans ?_
        rw [hconst, hwidth]
      rw [hsplit]
      refine (add_le_add hsum hlast).trans (le_of_eq ?_)
      rw [Finset.sum_range_succ (fun j => 1 / (N:ℝ) * ((up (U.getD j 0) 12 : ℝ) / S)) i |>.symm,
        Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have hlo : ((∑ j ∈ Finset.range i, dn (L.getD j 0) 12 : ℕ) : ℝ) / (N * S) ≤
        ∫ u in (0:ℝ)..t, r k u ^ 12 := by
      have hlast : 0 ≤ ∫ u in (i:ℝ) / N..t, r k u ^ 12 :=
        integral_nonneg ht1 fun u hu => le_trans (by positivity)
          (htab i hi u hu.1 (hu.2.trans ht2)).1
      have hsum : (∑ j ∈ Finset.range i, 1 / N * ((dn (L.getD j 0) 12 : ℝ) / S)) ≤
          ∑ j ∈ Finset.range i, ∫ u in ((j:ℕ):ℝ) / N..((j + 1 : ℕ):ℝ) / N, r k u ^ 12 := by
        refine Finset.sum_le_sum fun j hj => ?_
        have hjN : j < N := (Finset.mem_range.1 hj).trans hi
        refine le_trans (le_of_eq ?_) (integral_mono_on (hle j) intervalIntegrable_const (hint _ _)
          fun u hu => (htab j hjN u hu.1 (by simpa only [Nat.cast_add, Nat.cast_one] using hu.2)).1)
        rw [hconst, hwidth]
      rw [hsplit]
      refine le_trans (le_of_eq ?_) (le_add_of_le_of_nonneg hsum hlast)
      rw [Nat.cast_sum, Finset.sum_div]
      exact Finset.sum_congr rfl fun j _ => by field_simp
    have ht : t ∈ Set.Icc (0:ℝ) 1 := ⟨le_trans (by positivity) ht1, ht2.trans (cell_le_one hi)⟩
    have hr : r (k + 1) t = 1 - ∫ u in (0:ℝ)..t, r k u ^ 12 := rfl
    have h0 := (r_mem (k + 1) t ht).1
    have e1 : (tables (k + 1)).1.getD i 0 =
        S - ((∑ j ∈ Finset.range (i + 1), up (U.getD j 0) 12) + (N - 1)) / N := by
      show (scanL (fun x => up x 12) S N 0 U).getD i 0 = _
      rw [getD_scanL _ _ _ U 0 i (hU ▸ hi), Nat.zero_add]
    have e2 : (tables (k + 1)).2.getD i 0 =
        S - (∑ j ∈ Finset.range i, dn (L.getD j 0) 12) / N := by
      show (scanU (fun x => dn x 12) S N 0 L).getD i 0 = _
      rw [getD_scanU _ _ _ L 0 i (hL ▸ hi), Nat.zero_add]
    rw [e1, e2]
    generalize (∑ j ∈ Finset.range (i + 1), up (U.getD j 0) 12) = A at hhi ⊢
    generalize (∑ j ∈ Finset.range i, dn (L.getD j 0) 12) = B at hlo ⊢
    have hNn : 0 < N := by decide
    constructor
    · rcases le_total ((A + (N - 1)) / N) S with h | h
      · have hc : A ≤ (A + (N - 1)) / N * N := by
          have h1 := Nat.div_add_mod (A + (N - 1)) N
          have h2 := Nat.mod_lt (A + (N - 1)) hNn
          rw [mul_comm]; omega
        have hcR : (A:ℝ) ≤ (((A + (N - 1)) / N : ℕ) : ℝ) * N := by exact_mod_cast hc
        have : (A:ℝ) / (N * S) ≤ (((A + (N - 1)) / N : ℕ) : ℝ) / S := by
          rw [div_le_div_iff₀ (mul_pos hN hS) hS]
          nlinarith
        rw [Nat.cast_sub h, sub_div, div_self hS.ne', hr]
        linarith
      · rw [Nat.sub_eq_zero_of_le h, Nat.cast_zero, zero_div]
        exact h0
    · have hf : B / N * N ≤ B := Nat.div_mul_le_self _ _
      have hfR : ((B / N : ℕ) : ℝ) * N ≤ B := by exact_mod_cast hf
      have h1 : ((B / N : ℕ) : ℝ) / S ≤ (B:ℝ) / (N * S) := by
        rw [div_le_div_iff₀ hS (mul_pos hN hS)]
        nlinarith
      have h2 : ((B / N : ℕ) : ℝ) / S ≤ 1 := by
        rw [hr] at h0
        linarith
      rw [div_le_one hS] at h2
      have h3 : B / N ≤ S := by exact_mod_cast h2
      rw [Nat.cast_sub h3, sub_div, div_self hS.ne', hr]
      linarith

theorem list_sum_eq (f : ℕ → ℕ) : ∀ l : List ℕ,
    (l.map f).sum = ∑ j ∈ Finset.range l.length, f (l.getD j 0)
  | [] => by simp
  | a :: l => by
    rw [List.map_cons, List.sum_cons, list_sum_eq f l, List.length_cons, Finset.sum_range_succ',
      add_comm]
    simp only [List.getD_cons_succ, List.getD_cons_zero]

theorem one_eighth_lt_integral : (1:ℝ) / 8 < ∫ t in (0:ℝ)..1, r 5 t ^ 16 := by
  obtain ⟨hL, -, H⟩ := good 5
  have hcert := certificate
  rw [list_sum_eq, hL] at hcert
  have hN := N_pos
  have hS := S_pos
  set L := (tables 5).1
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun u => r 5 u ^ 16) MeasureTheory.volume a b :=
    fun a b => ((r_continuous 5).pow 16).intervalIntegrable a b
  have hsum : (∑ j ∈ Finset.range N, 1 / N * ((dn (L.getD j 0) 16 : ℝ) / S)) ≤
      ∑ j ∈ Finset.range N, ∫ u in ((j:ℕ):ℝ) / N..((j + 1 : ℕ):ℝ) / N, r 5 u ^ 16 := by
    refine Finset.sum_le_sum fun j hj => ?_
    have hjN : j < N := Finset.mem_range.1 hj
    have hle : (j:ℝ) / N ≤ ((j + 1 : ℕ):ℝ) / N := by gcongr; omega
    refine le_trans (le_of_eq ?_) (integral_mono_on hle intervalIntegrable_const (hint _ _)
      fun u hu => dn_le (H j hjN u hu.1 (by
        simpa only [Nat.cast_add, Nat.cast_one] using hu.2)).1 16)
    rw [integral_const, smul_eq_mul]
    push_cast; ring
  rw [sum_integral_adjacent_intervals (a := fun j : ℕ => (j:ℝ) / N) fun j _ => hint _ _] at hsum
  simp only [Nat.cast_zero, zero_div, div_self hN.ne'] at hsum
  refine lt_of_lt_of_le ?_ hsum
  have hR : (N:ℝ) * S < 8 * ((∑ j ∈ Finset.range N, dn (L.getD j 0) 16 : ℕ) : ℝ) := by
    exact_mod_cast hcert
  have e : (∑ j ∈ Finset.range N, 1 / (N:ℝ) * ((dn (L.getD j 0) 16 : ℝ) / S)) =
      ((∑ j ∈ Finset.range N, dn (L.getD j 0) 16 : ℕ) : ℝ) / (N * S) := by
    rw [Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by field_simp
  rw [e, div_lt_div_iff₀ (by norm_num) (mul_pos hN hS)]
  linarith

end Hypergraph.Greedy
