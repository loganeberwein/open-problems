import TypeB.Check
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.RingTheory.Polynomial.Vieta
import Mathlib.Analysis.Calculus.LocalExtr.Polynomial

/-!
# Newton's inequalities and ultra-log-concavity of the coefficients of `B_n`
-/

namespace TypeB

open Polynomial Finset

theorem splits_derivative {p : ℝ[X]} (hp : p.Splits) : p.derivative.Splits := by
  rw [splits_iff_card_roots]
  refine le_antisymm (card_roots' _) ?_
  have h1 := card_roots_le_derivative p
  have h2 := splits_iff_card_roots.1 hp
  have h3 := natDegree_derivative_le p
  omega

theorem splits_iterate_derivative {p : ℝ[X]} (hp : p.Splits) (k : ℕ) :
    (derivative^[k] p).Splits := by
  induction k with
  | zero => exact hp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact splits_derivative ih

theorem splits_reverse {p : ℝ[X]} (hp : p.Splits) : p.reverse.Splits := by
  have key : ∀ M : Multiset ℝ, ((M.map fun r => X - C r).prod).reverse.Splits := by
    intro M
    induction M using Multiset.induction_on with
    | empty =>
      rw [Multiset.map_zero, Multiset.prod_zero, ← C_1, reverse_C]
      exact Splits.C _
    | cons a M ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, reverse_mul_of_domain]
      exact (Splits.of_natDegree_le_one
        ((reverse_natDegree_le _).trans (natDegree_X_sub_C_le a))).mul ih
  rw [hp.eq_prod_roots, reverse_mul_of_domain, reverse_C]
  exact (Splits.C _).mul (key _)

/-- a split real quadratic has non-negative discriminant -/
theorem disc_nonneg {p : ℝ[X]} (hp : p.Splits) (hd : p.natDegree = 2) :
    4 * p.coeff 0 * p.coeff 2 ≤ p.coeff 1 ^ 2 := by
  have hc : p.roots.card = 2 := by rw [splits_iff_card_roots.1 hp, hd]
  obtain ⟨x, y, hxy⟩ := Multiset.card_eq_two.1 hc
  have h := hp.eq_prod_roots
  rw [hxy] at h
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton] at h
  set a := p.leadingCoeff
  have e : p = C a * X ^ 2 + C (-(a * (x + y))) * X + C (a * (x * y)) := by
    rw [h]
    simp only [map_neg, map_mul, map_add]
    ring
  have c0 : p.coeff 0 = a * (x * y) := by
    rw [e]; simp [coeff_X_pow]
  have c1 : p.coeff 1 = -(a * (x + y)) := by
    rw [e]; simp [coeff_X_pow]
  have c2 : p.coeff 2 = a := by
    rw [e]; simp [coeff_X_pow, coeff_X, coeff_C]
  rw [c0, c1, c2]
  nlinarith [sq_nonneg (a * (x - y))]

/-- Lemma N(c): at a point `w` with `w² = -s` the recursion for the numerators collapses -/
theorem N_eval_sqrt {s : ℝ} {n : ℕ} (hn : 1 ≤ n) {w : ℂ} (hw : w ^ 2 = -(s : ℂ)) :
    (NC s (n + 1)).eval w
      = -(s : ℂ) * (1 + s) * (2 * (n : ℂ) - 1) * (w + s) * (NC s n).eval w := by
  rw [NC_succ hn w]
  have h0 : w ^ 2 + (s : ℂ) = 0 := by rw [hw]; ring
  rw [h0]
  simp only [hw]
  ring

/-- **Newton's inequalities** for a split real polynomial with positive coefficients, at the
index `j + 1`, where the degree is `j + 2 + e`. -/
theorem newton_aux {p : ℝ[X]} (hp : p.Splits) (j e : ℕ) (hd : p.natDegree = j + 2 + e)
    (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k) :
    4 * (p.coeff (j + 2) * ((j + 2).descFactorial j : ℝ) * (e.descFactorial e : ℝ))
        * (p.coeff j * (j.descFactorial j : ℝ) * ((2 + e).descFactorial e : ℝ))
      ≤ (p.coeff (j + 1) * ((j + 1).descFactorial j : ℝ) * ((1 + e).descFactorial e : ℝ)) ^ 2 := by
  set q := derivative^[j] p with hq
  have hqc : ∀ m, q.coeff m = ((m + j).descFactorial j : ℝ) * p.coeff (m + j) := by
    intro m
    rw [hq, coeff_iterate_derivative, nsmul_eq_mul]
  have hfac : ∀ m k : ℕ, (0 : ℝ) < ((m + k).descFactorial k : ℝ) := by
    intro m k
    have : (m + k).descFactorial k ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast Nat.pos_of_ne_zero this
  have hqd : q.natDegree = 2 + e := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · have := natDegree_iterate_derivative p j
      rw [← hq] at this
      omega
    · rw [hqc]
      exact (mul_pos (hfac _ _) (hpos _ (by omega))).ne'
  set r := q.reverse with hr
  have hrc : ∀ m ≤ 2 + e, r.coeff m = q.coeff (2 + e - m) := by
    intro m hm
    rw [hr, coeff_reverse, hqd, revAt_le hm]
  set t := derivative^[e] r with ht
  have htc : ∀ m, t.coeff m = ((m + e).descFactorial e : ℝ) * r.coeff (m + e) := by
    intro m
    rw [ht, coeff_iterate_derivative, nsmul_eq_mul]
  have t0 : t.coeff 0 = p.coeff (j + 2) * ((j + 2).descFactorial j : ℝ)
      * (e.descFactorial e : ℝ) := by
    rw [htc, hrc _ (by omega), hqc, show 2 + e - (0 + e) = 2 by omega, show 2 + j = j + 2 by omega,
      Nat.zero_add]
    ring
  have t1 : t.coeff 1 = p.coeff (j + 1) * ((j + 1).descFactorial j : ℝ)
      * ((1 + e).descFactorial e : ℝ) := by
    rw [htc, hrc _ (by omega), hqc, show 2 + e - (1 + e) = 1 by omega, show 1 + j = j + 1 by omega]
    ring
  have t2 : t.coeff 2 = p.coeff j * (j.descFactorial j : ℝ) * ((2 + e).descFactorial e : ℝ) := by
    rw [htc, hrc _ le_rfl, hqc, show 2 + e - (2 + e) = 0 by omega, Nat.zero_add]
    ring
  have htd : t.natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · have h0 := natDegree_iterate_derivative r e
      rw [← ht] at h0
      have : r.natDegree ≤ q.natDegree := reverse_natDegree_le q
      omega
    · rw [t2]
      have h1 : (0 : ℝ) < (j.descFactorial j : ℝ) := by simpa using hfac 0 j
      exact (mul_pos (mul_pos (hpos _ (by omega)) h1) (hfac _ _)).ne'
  have htsp : t.Splits :=
    splits_iterate_derivative (splits_reverse (splits_iterate_derivative hp j)) e
  have := disc_nonneg htsp htd
  rwa [t0, t1, t2] at this

/-- **Newton's inequalities**, normalised by binomial coefficients. -/
theorem newton {p : ℝ[X]} (hp : p.Splits) (hpos : ∀ k ≤ p.natDegree, 0 < p.coeff k)
    (k : ℕ) (h1 : 1 ≤ k) (h2 : k + 1 ≤ p.natDegree) :
    (p.coeff (k - 1) / (p.natDegree.choose (k - 1) : ℝ))
        * (p.coeff (k + 1) / (p.natDegree.choose (k + 1) : ℝ))
      ≤ (p.coeff k / (p.natDegree.choose k : ℝ)) ^ 2 := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  obtain ⟨e, he⟩ : ∃ e, p.natDegree = j + 2 + e := ⟨p.natDegree - (j + 2), by omega⟩
  have key := newton_aux hp j e he hpos
  rw [show j + 1 - 1 = j by omega, show j + 1 + 1 = j + 2 by omega, he]
  set d := j + 2 + e with hdd
  -- the falling factorials in terms of factorials
  have f : ∀ n k : ℕ, ((n + k).descFactorial k : ℝ) = (n + k).factorial / n.factorial := by
    intro n k
    rw [eq_div_iff (by positivity)]
    have := Nat.factorial_mul_descFactorial (Nat.le_add_left k n)
    rw [Nat.add_sub_cancel] at this
    rw [mul_comm]
    exact_mod_cast this
  have a1 : ((j + 2).descFactorial j : ℝ) = (j + 2).factorial / 2 := by
    rw [Nat.add_comm j 2, f 2 j]; simp
  have a2 : (e.descFactorial e : ℝ) = e.factorial := by rw [Nat.descFactorial_self]
  have a3 : (j.descFactorial j : ℝ) = j.factorial := by rw [Nat.descFactorial_self]
  have a4 : ((2 + e).descFactorial e : ℝ) = (e + 2).factorial / 2 := by
    rw [f 2 e, Nat.add_comm 2 e]; simp
  have a5 : ((j + 1).descFactorial j : ℝ) = (j + 1).factorial := by
    rw [Nat.add_comm j 1, f 1 j]; simp
  have a6 : ((1 + e).descFactorial e : ℝ) = (e + 1).factorial := by
    rw [f 1 e, Nat.add_comm 1 e]; simp
  rw [a1, a2, a3, a4, a5, a6] at key
  have c : ∀ k l : ℕ, k + l = d → (d.choose k : ℝ) = d.factorial / (k.factorial * l.factorial) := by
    intro k l h
    rw [Nat.cast_choose ℝ (show k ≤ d by omega), show d - k = l by omega]
  rw [c j (e + 2) (by omega), c (j + 1) (e + 1) (by omega), c (j + 2) e (by omega)]
  have hD : (0 : ℝ) < d.factorial := by positivity
  have lhs : p.coeff j / (d.factorial / ((j.factorial : ℝ) * (e + 2).factorial))
        * (p.coeff (j + 2) / (d.factorial / (((j + 2).factorial : ℝ) * e.factorial)))
      = (4 * (p.coeff (j + 2) * ((j + 2).factorial / 2) * e.factorial)
          * (p.coeff j * j.factorial * ((e + 2).factorial / 2))) / (d.factorial : ℝ) ^ 2 := by
    field_simp
    ring
  have rhs : (p.coeff (j + 1) / (d.factorial / (((j + 1).factorial : ℝ) * (e + 1).factorial))) ^ 2
      = (p.coeff (j + 1) * (j + 1).factorial * (e + 1).factorial) ^ 2 / (d.factorial : ℝ) ^ 2 := by
    field_simp
  rw [lhs, rhs]
  exact div_le_div_of_nonneg_right key (by positivity)

/-- the coefficients of `B_n` up to degree `n - 1` are positive -/
theorem B_coeff_pos (n : ℕ) (hn : 2 ≤ n) (k : ℕ) (hk : k ≤ n - 1) : 0 < (B n).coeff k := by
  obtain ⟨τ, -, hneg, h, -⟩ := conjecture_4_13 n hn
  have e : B n = ((Finset.univ.val.map fun i => -τ i).map fun r => X + C r).prod := by
    rw [h, Multiset.map_map]
    exact Finset.prod_congr rfl fun i _ => by simp [sub_eq_add_neg]
  have hc : (Finset.univ.val.map fun i => -τ i).card = n - 1 := by simp
  rw [e, Multiset.prod_X_add_C_coeff _ (by omega), hc]
  set M := Finset.univ.val.map fun i => -τ i with hM
  have hMpos : ∀ x ∈ M, 0 < x := by
    intro x hx
    rw [hM, Multiset.mem_map] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact neg_pos.2 (hneg i)
  unfold Multiset.esymm
  have hpow : ∀ t ∈ M.powersetCard (n - 1 - k), 0 < t.prod := by
    intro t ht
    rw [Multiset.mem_powersetCard] at ht
    exact Multiset.prod_pos fun x hx => hMpos x (Multiset.mem_of_le ht.1 hx)
  have hne : M.powersetCard (n - 1 - k) ≠ 0 := by
    rw [← Multiset.card_pos, Multiset.card_powersetCard, hc]
    exact Nat.choose_pos (by omega)
  obtain ⟨t, ht⟩ := Multiset.exists_mem_of_ne_zero hne
  refine lt_of_lt_of_le (hpow t ht) (Multiset.single_le_sum ?_ _ (Multiset.mem_map_of_mem _ ht))
  intro x hx
  obtain ⟨u, hu, rfl⟩ := Multiset.mem_map.1 hx
  exact (hpow u hu).le

/-- **Ultra-log-concavity of the coefficients of `B_n`.** For `n ≥ 2` the coefficients of
`x^0, ..., x^(n-1)` are positive and satisfy Newton's inequalities. -/
theorem B_ultraLogConcave (n : ℕ) (hn : 2 ≤ n) :
    (∀ k ≤ n - 1, 0 < (B n).coeff k) ∧
    ∀ k, 1 ≤ k → k + 1 ≤ n - 1 →
      ((B n).coeff (k - 1) / ((n - 1).choose (k - 1) : ℝ))
          * ((B n).coeff (k + 1) / ((n - 1).choose (k + 1) : ℝ))
        ≤ ((B n).coeff k / ((n - 1).choose k : ℝ)) ^ 2 := by
  have hd : (B n).natDegree = n - 1 := (B_monic_natDegree n).2
  refine ⟨B_coeff_pos n hn, fun k h1 h2 => ?_⟩
  have := newton (B_splits n) (p := B n) (hd ▸ B_coeff_pos n hn) k h1 (hd ▸ h2)
  rwa [hd] at this

end TypeB

#print axioms TypeB.N_eval_sqrt
#print axioms TypeB.newton
#print axioms TypeB.B_ultraLogConcave
