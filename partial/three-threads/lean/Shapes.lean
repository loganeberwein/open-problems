/-
Natural descents of straight shapes (three-threads.pdf, Section 3): the determinant of the order
polynomial, its row factorization for any number of rows, the multisets `[k, b]`, and the two ways
a numerator is shown to be real-rooted (one multiset, or a box family).
-/
import BoxLemma
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

open Polynomial Finset

namespace NaturalDescents

/-- `Omega_lambda(m+1)`, for `l : Fin r → ℕ` weakly decreasing: the determinant (5) of the note
(the strict-column order polynomial of the shape). -/
def omega {r : ℕ} (l : Fin r → ℕ) (m : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin r =>
    if j.val ≤ m + i.val then (Nat.choose (l i + m) (m + i.val - j.val) : ℤ) else 0)

/-- `P` is the natural-descent polynomial: `P = (1-t)^(n+1) * ∑ omega l m t^m`. -/
def IsNumerator (n : ℕ) (w : ℕ → ℤ) (P : ℤ[X]) : Prop :=
  (P : PowerSeries ℤ) = (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk w

/-! ### Row factorization of the determinant -/

/-- the determinant left after pulling `(a_i + m)! / ((m+i)! (a_i+r-1-i)!)` out of row `i` -/
def Gdet {r : ℕ} (l : Fin r → ℕ) (m : ℕ) : ℤ :=
  Matrix.det (Matrix.of fun i j : Fin r =>
    (((m + i.val).descFactorial j.val * (l i + j.val + 1 - i.val).ascFactorial (r - 1 - j.val) : ℕ) : ℤ))

theorem entry_factor (a m i j r : ℕ) (hi : i < r) (hj : j < r) :
    (if j ≤ m + i then Nat.choose (a + m) (m + i - j) else 0) * ((m + i).factorial * (a + r - 1 - i).factorial)
      = (a + m).factorial * ((m + i).descFactorial j * (a + j + 1 - i).ascFactorial (r - 1 - j)) := by
  by_cases h1 : j ≤ m + i
  · rw [if_pos h1]
    by_cases h2 : i ≤ a + j
    · have e1 := Nat.choose_mul_factorial_mul_factorial (show m + i - j ≤ a + m by omega)
      have e2 := Nat.factorial_mul_descFactorial h1
      have e3 := Nat.factorial_mul_ascFactorial (a + j - i) (r - 1 - j)
      rw [show a + m - (m + i - j) = a + j - i by omega] at e1
      rw [show a + j - i + 1 = a + j + 1 - i by omega,
        show a + j - i + (r - 1 - j) = a + r - 1 - i by omega] at e3
      rw [← e1, ← e2, ← e3]
      ring
    · rw [Nat.choose_eq_zero_of_lt (by omega), show a + j + 1 - i = 0 by omega]
      obtain ⟨k, hk⟩ : ∃ k, r - 1 - j = k + 1 := ⟨r - 2 - j, by omega⟩
      rw [hk, Nat.zero_ascFactorial]
      simp
  · rw [if_neg h1, Nat.descFactorial_of_lt (by omega)]
    simp

theorem omega_factor {r : ℕ} (l : Fin r → ℕ) (m : ℕ) :
    omega l m * ∏ i : Fin r, (((m + i.val).factorial * (l i + r - 1 - i.val).factorial : ℕ) : ℤ)
      = (∏ i : Fin r, ((l i + m).factorial : ℤ)) * Gdet l m := by
  unfold omega Gdet
  rw [mul_comm, ← Matrix.det_mul_column, ← Matrix.det_mul_column]
  congr 1
  ext i j
  have := congrArg (fun n : ℕ => (n : ℤ)) (entry_factor (l i) m i.val j.val r i.isLt j.isLt)
  simp only [Matrix.of_apply]
  push_cast at this ⊢
  rw [mul_comm]
  exact this

/-! ### The multisets `[k, b]` -/

/-- `{k, k+1, …, b}` -/
def seg (k b : ℕ) : Multiset ℝ := (Multiset.range (b + 1 - k)).map fun i : ℕ => ((i + k : ℕ) : ℝ)

theorem seg_empty {k b : ℕ} (h : b < k) : seg k b = 0 := by
  rw [seg, show b + 1 - k = 0 by omega]
  rfl

theorem seg_top {k b : ℕ} (h : k ≤ b + 1) : seg k (b + 1) = ((b + 1 : ℕ) : ℝ) ::ₘ seg k b := by
  rw [seg, seg, show b + 1 + 1 - k = (b + 1 - k) + 1 by omega, Multiset.range_succ,
    Multiset.map_cons, show b + 1 - k + k = b + 1 by omega]

theorem seg_map_succ (k b : ℕ) : (seg k b).map (· + 1) = seg (k + 1) (b + 1) := by
  rw [seg, seg, Multiset.map_map, show b + 1 + 1 - (k + 1) = b + 1 - k by omega]
  refine Multiset.map_congr rfl fun i _ => ?_
  simp only [Function.comp]
  push_cast
  ring

theorem seg_bot {k b : ℕ} (h : k ≤ b) : seg k b = (k : ℝ) ::ₘ seg (k + 1) b := by
  induction b with
  | zero =>
    obtain rfl : k = 0 := by omega
    rw [seg_empty (show 0 < 0 + 1 by omega)]
    rfl
  | succ b ih =>
    rcases h.lt_or_eq with h' | h'
    · rw [seg_top (by omega), ih (by omega), seg_top (show k + 1 ≤ b + 1 by omega), Multiset.cons_swap]
    · subst h'
      rw [seg_top (by omega), seg_empty (show b < b + 1 by omega),
        seg_empty (show b + 1 < b + 1 + 1 by omega)]

theorem card_seg (k b : ℕ) : (seg k b).card = b + 1 - k := by simp [seg]

theorem base_eq_seg (L : ℕ) : BoxProof.base L = seg 1 L := by
  rw [BoxProof.base, seg, show L + 1 - 1 = L by omega]
  refine Multiset.map_congr rfl fun i _ => ?_
  push_cast
  ring

theorem mem_seg {k b : ℕ} {a : ℝ} (h : a ∈ seg k b) : (k : ℝ) ≤ a ∧ a ≤ b := by
  obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 h
  rw [Multiset.mem_range] at hi
  exact ⟨by exact_mod_cast (show k ≤ i + k by omega), by exact_mod_cast (show i + k ≤ b by omega)⟩

theorem fval_cons (a : ℝ) (b : Multiset ℝ) (m : ℕ) :
    fval (a ::ₘ b) m = ((m : ℝ) + a) * fval b m := by simp [fval]

theorem fval_add (b c : Multiset ℝ) (m : ℕ) : fval (b + c) m = fval b m * fval c m := by
  simp [fval]

theorem fval_zero (m : ℕ) : fval 0 m = 1 := by simp [fval]

/-- `∏_{s=k}^{b} (m+s) = (m+b)! / (m+k-1)!` -/
theorem fval_seg (k b m : ℕ) (hk : 1 ≤ k) (h : k ≤ b + 1) :
    fval (seg k b) m * ((m + k - 1).factorial : ℝ) = ((m + b).factorial : ℝ) := by
  induction b with
  | zero =>
    obtain rfl : k = 1 := by omega
    rw [seg_empty (by omega), fval_zero, one_mul, show m + 1 - 1 = m + 0 by omega]
  | succ b ih =>
    rcases h.lt_or_eq with h' | h'
    · rw [seg_top (by omega), fval_cons, mul_assoc, ih (by omega),
        show m + (b + 1) = (m + b) + 1 by omega, Nat.factorial_succ]
      push_cast
      ring
    · obtain rfl : k = b + 2 := by omega
      rw [seg_empty (by omega), fval_zero, one_mul,
        show m + (b + 2) - 1 = m + (b + 1) by omega]

/-! ### From the values to the numerator -/

theorem coe_map_numerator {n : ℕ} {w : ℕ → ℤ} {P : ℤ[X]} (hP : IsNumerator n w P) :
    ((P.map (Int.castRingHom ℝ) : ℝ[X]) : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk fun m => (w m : ℝ) := by
  have h := congrArg (PowerSeries.map (Int.castRingHom ℝ)) hP
  rw [← Polynomial.polynomial_map_coe, map_mul, map_pow, map_sub, map_one, PowerSeries.map_X] at h
  rw [h]
  congr 1

/-- values that are a combination of admissible `f_β` give a numerator that is that combination -/
theorem numerator_combination {ι : Type*} [Fintype ι] {n : ℕ} {w : ℕ → ℤ} {P : ℤ[X]}
    (hP : IsNumerator n w P) (β : ι → Multiset ℝ) (k : ι → ℝ) (hn : ∀ i, (β i).card = n)
    (hw : ∀ m, (w m : ℝ) = ∑ i, k i * fval (β i) m) (W : ι → ℝ[X])
    (hW : ∀ i, BoxProof.IsW (β i) (W i)) :
    P.map (Int.castRingHom ℝ) = ∑ i, C (k i) * W i := by
  apply Polynomial.coe_inj.1
  rw [coe_map_numerator hP]
  have e : (PowerSeries.mk fun m => (w m : ℝ)) =
      ∑ i, PowerSeries.C (k i) * PowerSeries.mk (BoxProof.fval (β i)) := by
    ext m
    rw [PowerSeries.coeff_mk, map_sum, hw]
    refine sum_congr rfl fun i _ => ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    rfl
  have hs : ((∑ i, C (k i) * W i : ℝ[X]) : PowerSeries ℝ) =
      ∑ i, PowerSeries.C (k i) * (W i : PowerSeries ℝ) := by
    rw [← Polynomial.coeToPowerSeries.ringHom_apply, map_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_mul, Polynomial.coe_C]
  rw [e, hs, mul_sum]
  refine sum_congr rfl fun i _ => ?_
  have := hW i
  unfold BoxProof.IsW at this
  rw [this, hn i]
  ring

/-- one multiset that contains `[1, L]` and lies in `[0, L+1]` (Lemma 3.2) -/
theorem splits_single {n : ℕ} {w : ℕ → ℤ} {P : ℤ[X]} (hP : IsNumerator n w P) (L : ℕ)
    (R : Multiset ℝ) (k : ℝ) (hR : ∀ a ∈ R, 0 ≤ a ∧ a ≤ (L : ℝ) + 1)
    (hn : (BoxProof.base L + R).card = n)
    (hw : ∀ m, (w m : ℝ) = k * fval (BoxProof.base L + R) m) :
    (P.map (Int.castRingHom ℝ)).Splits := by
  obtain ⟨Q, hQ, hg, -⟩ := BoxProof.class_good L R hR
  have := numerator_combination (ι := Unit) hP (fun _ => BoxProof.base L + R) (fun _ => k)
    (fun _ => hn) (fun m => by simpa using hw m) (fun _ => Q) (fun _ => hQ)
  rw [this]
  simpa using (Splits.C k).mul hg.splits

/-- a box family with nonnegative coefficients (Theorem 3.3) -/
theorem splits_box {ι : Type*} [Fintype ι] {n : ℕ} {w : ℕ → ℤ} {P : ℤ[X]} (hP : IsNumerator n w P)
    (L : ℕ) (hL : 1 ≤ L) (b₀ : Multiset ℝ) (β : ι → Multiset ℝ) (k : ι → ℝ) (hk : ∀ i, 0 ≤ k i)
    (h₀ : BoxProof.Adm L n b₀) (hβ : ∀ i, BoxProof.Adm L n (β i))
    (hlow : ∀ i, BoxProof.Dom b₀ (β i)) (hup : ∀ i, BoxProof.Dom (β i) (b₀.map (· + 1)))
    (hw : ∀ m, (w m : ℝ) = ∑ i, k i * fval (β i) m) : (P.map (Int.castRingHom ℝ)).Splits := by
  have ex : ∀ i, ∃ Q, BoxProof.IsW (β i) Q := by
    intro i
    obtain ⟨-, hr, hm⟩ := hβ i
    obtain ⟨V, hV⟩ := BoxProof.base_le_of_mem hm
    obtain ⟨Q, hQ, -⟩ := BoxProof.class_good L V fun a ha => by
      have := hr a (by rw [hV]; exact Multiset.mem_add.2 (Or.inr ha))
      exact ⟨by linarith [this.1], this.2⟩
    exact ⟨Q, hV ▸ hQ⟩
  choose W hW using ex
  rw [numerator_combination hP β k (fun i => (hβ i).1) hw W hW]
  exact BoxProof.box_family L n hL b₀ univ β k (fun i _ => hk i) h₀ (fun i _ => hβ i)
    (fun i _ => hlow i) (fun i _ => hup i) W (fun i _ => hW i)

end NaturalDescents
