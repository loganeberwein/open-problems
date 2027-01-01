/-
The box lemma for natural descents (three-threads.pdf, Lemmas 3.1, 3.2 and Theorem 3.3), for real
multisets.

The proof keeps all zeros simple, so no continuity argument is needed: the polynomials
`(1-t)^(n+1) ∑ ∏(m+b) t^m` met here have distinct zeros.
-/
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Polynomial Finset

namespace BoxProof

/-! ### Zeros above a point -/

/-- number of zeros of `P` in `(x, ∞)`, with multiplicity -/
noncomputable def N (P : ℝ[X]) (x : ℝ) : ℕ := P.roots.countP (x < ·)

/-- nonzero, nonnegative coefficients, all zeros real and simple -/
structure Good (P : ℝ[X]) : Prop where
  ne : P ≠ 0
  nonneg : ∀ i, 0 ≤ P.coeff i
  card : P.roots.card = P.natDegree
  nodup : P.roots.Nodup

theorem Good.splits {P : ℝ[X]} (h : Good P) : P.Splits := splits_iff_card_roots.2 h.card

theorem Good.lc_pos {P : ℝ[X]} (h : Good P) : 0 < P.leadingCoeff :=
  lt_of_le_of_ne (h.nonneg _) (Ne.symm (leadingCoeff_ne_zero.2 h.ne))

theorem Good.eval_pos {P : ℝ[X]} (h : Good P) {x : ℝ} (hx : 0 < x) : 0 < P.eval x := by
  rw [eval_eq_sum_range]
  refine sum_pos' (fun i _ => mul_nonneg (h.nonneg i) (pow_nonneg hx.le _))
    ⟨P.natDegree, self_mem_range_succ _, mul_pos ?_ (pow_pos hx _)⟩
  exact h.lc_pos

theorem Good.root_nonpos {P : ℝ[X]} (h : Good P) {r : ℝ} (hr : r ∈ P.roots) : r ≤ 0 := by
  by_contra hc
  have := h.eval_pos (not_le.1 hc)
  rw [(mem_roots'.1 hr).2] at this
  exact lt_irrefl _ this

theorem sign_prod (s : Multiset ℝ) (x : ℝ) (hs : ∀ r ∈ s, r ≠ x) :
    0 < (-1 : ℝ) ^ (s.countP (x < ·)) * (s.map fun r => x - r).prod := by
  induction s using Multiset.induction with
  | empty => simp
  | cons a s ih =>
    have ih' := ih fun r hr => hs r (Multiset.mem_cons_of_mem hr)
    have ha := hs a (Multiset.mem_cons_self _ _)
    rw [Multiset.map_cons, Multiset.prod_cons]
    rcases lt_or_gt_of_ne ha with h | h
    · rw [Multiset.countP_cons_of_neg _ (not_lt.2 h.le)]
      have := mul_pos (sub_pos.2 h) ih'
      linear_combination this
    · rw [Multiset.countP_cons_of_pos _ h, pow_succ]
      have := mul_pos (sub_pos.2 h) ih'
      linear_combination this

/-- the sign of a split polynomial with positive leading coefficient -/
theorem sign_eval {P : ℝ[X]} (hs : P.Splits) (hl : 0 < P.leadingCoeff) {x : ℝ}
    (hx : P.eval x ≠ 0) : 0 < (-1 : ℝ) ^ (N P x) * P.eval x := by
  have h0 : P ≠ 0 := by rintro rfl; simp at hl
  have e := congrArg (eval x) hs.eq_prod_roots
  rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map] at e
  have e' : (P.roots.map ((eval x) ∘ fun a => X - C a)) = P.roots.map fun r => x - r :=
    Multiset.map_congr rfl fun r _ => by simp
  rw [e'] at e
  have := mul_pos hl (sign_prod P.roots x fun r hr h => hx (h ▸ (mem_roots'.1 hr).2))
  rw [N, e]
  linear_combination this

/-- `N` is constant just to the right of any point -/
theorem exists_right (P Q : ℝ[X]) (x : ℝ) (hx : x < 0) :
    ∃ y, x < y ∧ y < 0 ∧ N P y = N P x ∧ N Q y = N Q x ∧ P.roots.countP (· = y) = 0 ∧
      Q.roots.countP (· = y) = 0 := by
  set T := (P.roots.toFinset ∪ Q.roots.toFinset ∪ {0}).filter (x < ·) with hT
  have hne : T.Nonempty := ⟨0, by simp [hT, hx]⟩
  set m := T.min' hne with hm
  have hxm : x < m := (mem_filter.1 (T.min'_mem hne)).2
  have hm0 : m ≤ 0 := T.min'_le 0 (by simp [hT, hx])
  obtain ⟨y, hxy, hym⟩ := exists_between hxm
  have key : ∀ R : ℝ[X], R.roots.toFinset ⊆ P.roots.toFinset ∪ Q.roots.toFinset ∪ {0} →
      N R y = N R x ∧ R.roots.countP (· = y) = 0 := by
    intro R hR
    have h1 : ∀ r ∈ R.roots, x < r → y < r := fun r hr h => hym.trans_le
      (T.min'_le r (mem_filter.2 ⟨hR (Multiset.mem_toFinset.2 hr), h⟩))
    refine ⟨Multiset.countP_congr rfl fun r hr => propext ⟨fun h => hxy.trans h, h1 r hr⟩, ?_⟩
    refine Multiset.countP_eq_zero.2 fun r hr h => ?_
    subst h
    exact lt_irrefl _ (h1 r hr hxy)
  have kP := key P (subset_union_left.trans subset_union_left)
  have kQ := key Q (subset_union_right.trans subset_union_left)
  exact ⟨y, hxy, hym.trans_le hm0, kP.1, kQ.1, kP.2, kQ.2⟩

/-- an inequality between zero counts that holds off the zeros holds everywhere left of `0` -/
theorem N_le_of_generic (P Q : ℝ[X]) (hP : P ≠ 0) (hQ : Q ≠ 0) (k : ℕ)
    (h : ∀ y < 0, P.eval y ≠ 0 → Q.eval y ≠ 0 → N P y ≤ N Q y + k) {x : ℝ} (hx : x < 0) :
    N P x ≤ N Q x + k := by
  obtain ⟨y, -, hy0, h1, h2, h3, h4⟩ := exists_right P Q x hx
  have ne : ∀ R : ℝ[X], R ≠ 0 → R.roots.countP (· = y) = 0 → R.eval y ≠ 0 := by
    intro R hR hc he
    exact Multiset.countP_eq_zero.1 hc y ((mem_roots hR).2 he) rfl
  rw [← h1, ← h2]
  exact h y hy0 (ne P hP h3) (ne Q hQ h4)

/-! ### A polynomial with enough zeros splits -/

theorem splits_of_roots {Z : ℝ[X]} (hZ : Z ≠ 0) (W : Finset ℝ) (hW : ∀ w ∈ W, Z.eval w = 0)
    (hd : Z.natDegree ≤ W.card + 1) : Z.roots.card = Z.natDegree := by
  have hle : W.val ≤ Z.roots := (Multiset.le_iff_subset W.nodup).2 fun w hw =>
    (mem_roots hZ).2 (hW w hw)
  obtain ⟨q, hq⟩ := (Multiset.prod_X_sub_C_dvd_iff_le_roots hZ W.val).2 hle
  have hq0 : q ≠ 0 := by rintro rfl; exact hZ (by simpa using hq)
  have hm : (W.val.map fun a => X - C a).prod.Monic :=
    monic_multiset_prod_of_monic _ _ fun a _ => monic_X_sub_C a
  have hdeg : Z.natDegree = W.card + q.natDegree := by
    conv_lhs => rw [hq]
    rw [hm.natDegree_mul' hq0, natDegree_multiset_prod_X_sub_C_eq_card]
    rfl
  have hroots : Z.roots = W.val + q.roots := by
    conv_lhs => rw [hq]
    rw [roots_mul (hq ▸ hZ), roots_multiset_prod_X_sub_C]
  have hqs : q.roots.card = q.natDegree := by
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show q.natDegree ≤ 1 by omega) with h | h
    · have := card_roots' q
      omega
    · have hd1 : q.degree = 1 := by rw [degree_eq_natDegree hq0, h]; rfl
      rw [roots_degree_eq_one hd1, h, Multiset.card_singleton]
  rw [hroots, Multiset.card_add, hqs, hdeg]
  rfl

/-! ### One step: multiplying the value sequence by `m + a` -/

/-- the numerator after multiplying the values by `m + a`, when the old numerator is `P` and `d` is
the degree of the values -/
noncomputable def step (d : ℕ) (a : ℝ) (P : ℝ[X]) : ℝ[X] :=
  C a * (1 - X) * P + C (d + 1 : ℝ) * X * P + X * (1 - X) * derivative P

theorem step_expand (d : ℕ) (a : ℝ) (P : ℝ[X]) :
    step d a P = C a * P + X * (C (d + 1 - a : ℝ) * P + derivative P - X * derivative P) := by
  simp only [step, map_sub, map_add]
  ring

theorem coeff_step_zero (d : ℕ) (a : ℝ) (P : ℝ[X]) : (step d a P).coeff 0 = a * P.coeff 0 := by
  rw [step_expand, coeff_add, coeff_C_mul, coeff_X_mul_zero, add_zero]

theorem coeff_step_succ (d : ℕ) (a : ℝ) (P : ℝ[X]) (i : ℕ) :
    (step d a P).coeff (i + 1) =
      (a + i + 1) * P.coeff (i + 1) + (d + 1 - a - i) * P.coeff i := by
  rw [step_expand, coeff_add, coeff_C_mul, coeff_X_mul, coeff_sub, coeff_add, coeff_C_mul,
    coeff_derivative]
  have : (X * derivative P).coeff i = i * P.coeff i := by
    cases i with
    | zero => simp
    | succ j =>
      rw [coeff_X_mul, coeff_derivative]
      push_cast
      ring
  rw [this]
  ring

theorem eval_step (d : ℕ) (a : ℝ) (P : ℝ[X]) (x : ℝ) :
    (step d a P).eval x = a * (1 - x) * P.eval x + (d + 1) * x * P.eval x +
      x * (1 - x) * (derivative P).eval x := by
  simp [step]

variable {d : ℕ} {a : ℝ} {P : ℝ[X]}

theorem step_nonneg (hn : ∀ i, 0 ≤ P.coeff i) (ha : 0 ≤ a) (hd : (P.natDegree : ℝ) + a ≤ d + 1) (i : ℕ) :
    0 ≤ (step d a P).coeff i := by
  cases i with
  | zero =>
    rw [coeff_step_zero]
    exact mul_nonneg ha (hn 0)
  | succ i =>
    rw [coeff_step_succ]
    refine add_nonneg (mul_nonneg (by positivity) (hn _)) ?_
    by_cases hi : i ≤ P.natDegree
    · have : (i:ℝ) ≤ P.natDegree := by exact_mod_cast hi
      exact mul_nonneg (by linarith) (hn _)
    · rw [coeff_eq_zero_of_natDegree_lt (not_le.1 hi), mul_zero]

theorem step_natDegree_le (h : Good P) : (step d a P).natDegree ≤ P.natDegree + 1 := by
  refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  rw [coeff_step_succ, coeff_eq_zero_of_natDegree_lt (by omega),
    coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]
  ring

theorem step_ne (hn : ∀ i, 0 ≤ P.coeff i) (hP : P ≠ 0) (ha : 0 ≤ a) (hd : (P.natDegree : ℝ) + a ≤ d + 1) :
    step d a P ≠ 0 := by
  intro h0
  have hP0 : 0 < P.leadingCoeff :=
    lt_of_le_of_ne (hn _) (Ne.symm (leadingCoeff_ne_zero.2 hP))
  rw [leadingCoeff] at hP0
  by_cases hδ : P.natDegree = 0
  · have := congrArg (fun Q : ℝ[X] => Q.coeff 1) h0
    simp only [coeff_step_succ, coeff_zero] at this
    rw [hδ] at hP0
    rw [coeff_eq_zero_of_natDegree_lt (show P.natDegree < 0 + 1 by omega)] at this
    by_cases hz : a = 0
    · subst hz
      have h1 : (0:ℝ) < ((d:ℝ) + 1 - 0 - ((0:ℕ):ℝ)) * P.coeff 0 :=
        mul_pos (by push_cast; simp only [sub_zero]; positivity) hP0
      rw [mul_zero, zero_add] at this
      exact h1.ne' this
    · have h2 := congrArg (fun Q : ℝ[X] => Q.coeff 0) h0
      simp only [coeff_step_zero, coeff_zero] at h2
      exact (mul_ne_zero hz hP0.ne') h2
  · obtain ⟨j, hj⟩ : ∃ j, P.natDegree = j + 1 := ⟨P.natDegree - 1, by omega⟩
    have := congrArg (fun Q : ℝ[X] => Q.coeff (j + 1)) h0
    simp only [coeff_step_succ, coeff_zero] at this
    rw [hj] at hP0
    have h1 : 0 < (a + j + 1) * P.coeff (j + 1) := mul_pos (by positivity) hP0
    have h2 : (0:ℝ) ≤ (d + 1 - a - j) * P.coeff j := by
      have : (j:ℝ) + 1 + a ≤ d + 1 := by
        have := hd
        rw [hj] at this
        push_cast at this
        linarith
      exact mul_nonneg (by linarith) (hn _)
    linarith

/-- at a negative zero of `P` the sign of `step` is opposite to the number of zeros above -/
theorem sign_step_root (h : Good P) {ρ : ℝ} (hρ : ρ ∈ P.roots) (hn : ρ < 0) :
    0 < (-1 : ℝ) ^ (N P ρ + 1) * (step d a P).eval ρ := by
  have h0 : P.eval ρ = 0 := (mem_roots'.1 hρ).2
  obtain ⟨U, hU⟩ := dvd_iff_isRoot.2 (show P.IsRoot ρ from h0)
  have hU0 : U ≠ 0 := by rintro rfl; exact h.ne (by simpa using hU)
  have hroots : P.roots = ρ ::ₘ U.roots := by
    conv_lhs => rw [hU]
    rw [roots_mul (hU ▸ h.ne), roots_X_sub_C, Multiset.singleton_add]
  have hρU : ρ ∉ U.roots := by
    have := h.nodup
    rw [hroots, Multiset.nodup_cons] at this
    exact this.1
  have hUs : U.Splits := h.splits.of_dvd h.ne ⟨X - C ρ, by rw [mul_comm]; exact hU⟩
  have hUl : 0 < U.leadingCoeff := by
    have := h.lc_pos
    rw [hU, leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this
    exact this
  have hUe : U.eval ρ ≠ 0 := fun e => hρU ((mem_roots hU0).2 e)
  have hN : N P ρ = N U ρ := by
    rw [N, N, hroots, Multiset.countP_cons_of_neg _ (lt_irrefl ρ)]
  have hder : (derivative P).eval ρ = U.eval ρ := by
    conv_lhs => rw [hU]
    simp [derivative_mul]
  have := mul_pos (mul_pos (neg_pos.2 hn) (show (0:ℝ) < 1 - ρ by linarith))
    (sign_eval hUs hUl hUe)
  rw [eval_step, h0, hder, hN, pow_succ]
  linear_combination this

/-- if `P` vanishes at `0`, then `step` is negative just left of `0` -/
theorem step_neg_near (h : Good P) (ha : 0 ≤ a) (h0 : P.eval 0 = 0) {l : ℝ} (hl : l < 0) :
    ∃ c, l < c ∧ c < 0 ∧ (step d a P).eval c < 0 := by
  have hd1 : 0 < (derivative P).eval 0 := by
    have hρ : (0:ℝ) ∈ P.roots := (mem_roots h.ne).2 h0
    obtain ⟨U, hU⟩ := dvd_iff_isRoot.2 (show P.IsRoot 0 from h0)
    have hroots : P.roots = 0 ::ₘ U.roots := by
      conv_lhs => rw [hU]
      rw [roots_mul (hU ▸ h.ne), roots_X_sub_C, Multiset.singleton_add]
    have hU0 : U ≠ 0 := by rintro rfl; exact h.ne (by simpa using hU)
    have h0U : (0:ℝ) ∉ U.roots := by
      have := h.nodup
      rw [hroots, Multiset.nodup_cons] at this
      exact this.1
    have e : (derivative P).eval 0 = U.eval 0 := by
      conv_lhs => rw [hU]
      simp [derivative_mul]
    have hne : U.eval 0 ≠ 0 := fun e => h0U ((mem_roots hU0).2 e)
    have : 0 ≤ (derivative P).eval 0 := by
      rw [← coeff_zero_eq_eval_zero, coeff_derivative]
      exact mul_nonneg (h.nonneg _) (by positivity)
    exact lt_of_le_of_ne this (by rw [e]; exact hne.symm)
  set Z := step d a P with hZ
  have hZ0 : Z.eval 0 = 0 := by rw [hZ, eval_step, h0]; ring
  have hZd : (derivative Z).eval 0 = (a + 1) * (derivative P).eval 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_derivative, hZ, coeff_step_succ,
      ← coeff_zero_eq_eval_zero (derivative P), coeff_derivative,
      coeff_zero_eq_eval_zero P, h0]
    push_cast
    ring
  obtain ⟨V, hV⟩ := dvd_iff_isRoot.2 (show Z.IsRoot 0 from hZ0)
  have hV0 : 0 < V.eval 0 := by
    have : (derivative Z).eval 0 = V.eval 0 := by
      conv_lhs => rw [hV]
      simp [derivative_mul]
    rw [← this, hZd]
    exact mul_pos (by linarith) hd1
  obtain ⟨ε, hε, hb⟩ := Metric.continuousAt_iff.1 (V.continuous.continuousAt (x := 0)) _ hV0
  set c := max (l / 2) (-(ε / 2)) with hc
  have hc0 : c < 0 := max_lt (by linarith) (by linarith)
  refine ⟨c, lt_of_lt_of_le (by linarith) (le_max_left _ _), hc0, ?_⟩
  have hdist : dist c 0 < ε := by
    rw [Real.dist_eq, sub_zero, abs_of_neg hc0]
    have := le_max_right (l / 2) (-(ε / 2))
    linarith
  have hVc : 0 < V.eval c := by
    have := hb hdist
    rw [Real.dist_eq, abs_lt] at this
    linarith [this.1]
  rw [hV, eval_mul, eval_sub, eval_X, eval_C, sub_zero]
  exact mul_neg_of_neg_of_pos hc0 hVc

/-- an intermediate value with a sign change -/
theorem root_between (Q : ℝ[X]) {l r : ℝ} (h : l < r) (k : ℕ)
    (hl : 0 < (-1 : ℝ) ^ (k + 1) * Q.eval l) (hr : 0 < (-1 : ℝ) ^ k * Q.eval r) :
    ∃ w, l < w ∧ w < r ∧ Q.eval w = 0 := by
  set R := C ((-1 : ℝ) ^ k) * Q with hR
  have h1 : R.eval l < 0 := by
    rw [hR, eval_mul, eval_C]
    rw [pow_succ] at hl
    linarith
  have h2 : 0 < R.eval r := by rwa [hR, eval_mul, eval_C]
  obtain ⟨w, hw, he⟩ := intermediate_value_Ioo h.le R.continuous.continuousOn ⟨h1, h2⟩
  refine ⟨w, hw.1, hw.2, ?_⟩
  simp only [hR, eval_mul, eval_C] at he
  exact (mul_eq_zero.1 he).resolve_left (pow_ne_zero _ (by norm_num))

/-- every zero `ρ` of `P` is followed by a zero of `step` before the next zero of `P` -/
theorem exists_next (h : Good P) (ha : 0 ≤ a) {ρ : ℝ} (hρ : ρ ∈ P.roots) :
    ∃ w, (step d a P).eval w = 0 ∧ ρ ≤ w ∧ w ≤ 0 ∧ (ρ < 0 → ρ < w) ∧
      ∀ σ ∈ P.roots, ρ < σ → w < σ := by
  have h0 : P.eval ρ = 0 := (mem_roots'.1 hρ).2
  rcases (h.root_nonpos hρ).lt_or_eq with hn | rfl
  swap
  · refine ⟨0, ?_, le_rfl, le_rfl, fun hc => absurd hc (lt_irrefl _), fun σ hσ hc => ?_⟩
    · rw [eval_step, h0]; ring
    · exact absurd (h.root_nonpos hσ) (not_le.2 hc)
  have hs := sign_step_root (d := d) (a := a) h hρ hn
  set T := P.roots.toFinset.filter (ρ < ·) with hT
  by_cases hne : T.Nonempty
  · set σ := T.min' hne with hσ
    have hσm := mem_filter.1 (T.min'_mem hne)
    have hσr : σ ∈ P.roots := Multiset.mem_toFinset.1 hσm.1
    have hρσ : ρ < σ := hσm.2
    have hmin : ∀ τ ∈ P.roots, ρ < τ → σ ≤ τ := fun τ hτ hc =>
      T.min'_le τ (mem_filter.2 ⟨Multiset.mem_toFinset.2 hτ, hc⟩)
    have hN : N P ρ = N P σ + 1 := by
      have e : Multiset.filter (ρ < ·) P.roots = σ ::ₘ Multiset.filter (σ < ·) P.roots := by
        refine (Multiset.Nodup.ext (h.nodup.filter _) ?_).2 fun τ => ?_
        · rw [Multiset.nodup_cons]
          exact ⟨fun hc => lt_irrefl _ (Multiset.mem_filter.1 hc).2, h.nodup.filter _⟩
        rw [Multiset.mem_cons, Multiset.mem_filter, Multiset.mem_filter]
        constructor
        · rintro ⟨hτ, hc⟩
          rcases (hmin τ hτ hc).lt_or_eq with h1 | h1
          · exact Or.inr ⟨hτ, h1⟩
          · exact Or.inl h1.symm
        · rintro (rfl | ⟨hτ, hc⟩)
          · exact ⟨hσr, hρσ⟩
          · exact ⟨hτ, hρσ.trans hc⟩
      rw [N, N, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter, e,
        Multiset.card_cons]
    have finish : ∀ w, (step d a P).eval w = 0 → ρ < w → w < σ →
        ∃ w, (step d a P).eval w = 0 ∧ ρ ≤ w ∧ w ≤ 0 ∧ (ρ < 0 → ρ < w) ∧
          ∀ τ ∈ P.roots, ρ < τ → w < τ := fun w hw h1 h2 =>
      ⟨w, hw, h1.le, h2.le.trans (h.root_nonpos hσr), fun _ => h1,
        fun τ hτ hc => h2.trans_le (hmin τ hτ hc)⟩
    rcases (h.root_nonpos hσr).lt_or_eq with hσ0 | hσ0
    · have hs' := sign_step_root (d := d) (a := a) h hσr hσ0
      obtain ⟨w, h1, h2, h3⟩ := root_between (step d a P) hρσ (N P σ + 1) (by rwa [← hN]) hs'
      exact finish w h3 h1 h2
    · have hNσ : N P σ = 0 := by
        refine Multiset.countP_eq_zero.2 fun τ hτ hc => ?_
        rw [hσ0] at hc
        exact absurd (h.root_nonpos hτ) (not_le.2 hc)
      have hP0 : P.eval 0 = 0 := by
        have h' : P.eval σ = 0 := (mem_roots'.1 hσr).2
        rwa [hσ0] at h'
      obtain ⟨c, hc1, hc2, hc3⟩ := step_neg_near (d := d) h ha hP0 hn
      obtain ⟨w, h1, h2, h3⟩ := root_between (step d a P) hc1 1
        (by rw [hN, hNσ] at hs; simpa using hs) (by simpa using neg_pos.2 hc3)
      exact finish w h3 h1 (h2.trans (hσ0 ▸ hc2))
  · have hnone : ∀ τ ∈ P.roots, ¬ ρ < τ := fun τ hτ hc =>
      hne ⟨τ, mem_filter.2 ⟨Multiset.mem_toFinset.2 hτ, hc⟩⟩
    have hN : N P ρ = 0 := Multiset.countP_eq_zero.2 hnone
    have hP0 : 0 < P.eval 0 := by
      have h1 : 0 ≤ P.eval 0 := by rw [← coeff_zero_eq_eval_zero]; exact h.nonneg 0
      exact h1.lt_of_ne fun e => hnone 0 ((mem_roots h.ne).2 e.symm) hn
    have hneg : (step d a P).eval ρ < 0 := by
      rw [hN] at hs; simpa using hs
    rcases ha.lt_or_eq with ha' | ha'
    · have h2 : 0 < (step d a P).eval 0 := by
        rw [← coeff_zero_eq_eval_zero, coeff_step_zero, coeff_zero_eq_eval_zero]
        exact mul_pos ha' hP0
      obtain ⟨w, h1, h3, h4⟩ := root_between (step d a P) hn 0 (by simpa using neg_pos.2 hneg)
        (by simpa using h2)
      exact ⟨w, h4, h1.le, h3.le, fun _ => h1, fun τ hτ hc => absurd hc (hnone τ hτ)⟩
    · refine ⟨0, ?_, hn.le, le_rfl, fun _ => hn, fun τ hτ hc => absurd hc (hnone τ hτ)⟩
      rw [eval_step, ← ha']; ring

/-- the step preserves `Good`, and the number of zeros above any point grows by `0` or `1` -/
theorem step_good (h : Good P) (ha : 0 ≤ a) (hd : (P.natDegree : ℝ) + a ≤ d + 1) :
    Good (step d a P) ∧ ∀ x, N P x ≤ N (step d a P) x ∧ N (step d a P) x ≤ N P x + 1 := by
  set Z := step d a P with hZ
  have hZne : Z ≠ 0 := step_ne h.nonneg h.ne ha hd
  set S := P.roots.toFinset with hS
  have hSv : S.val = P.roots := by rw [hS, Multiset.toFinset_val, h.nodup.dedup]
  have hScard : S.card = P.natDegree := by rw [← h.card, ← hSv]; rfl
  have hmem : ∀ ρ, ρ ∈ S ↔ ρ ∈ P.roots := fun ρ => Multiset.mem_toFinset
  choose! w hw using fun ρ (hρ : ρ ∈ P.roots) => exists_next (d := d) (a := a) h ha hρ
  have wmono : ∀ ρ ∈ S, ∀ σ ∈ S, ρ < σ → w ρ < w σ := fun ρ hρ σ hσ hc =>
    ((hw ρ ((hmem _).1 hρ)).2.2.2.2 σ ((hmem _).1 hσ) hc).trans_le (hw σ ((hmem _).1 hσ)).2.1
  have winj : Set.InjOn w S := by
    intro ρ hρ σ hσ e
    rcases lt_trichotomy ρ σ with hc | hc | hc
    · exact absurd e (wmono ρ hρ σ hσ hc).ne
    · exact hc
    · exact absurd e (wmono σ hσ ρ hρ hc).ne'
  set W := S.image w with hW
  have hWcard : W.card = P.natDegree := by rw [hW, card_image_of_injOn winj, hScard]
  have hWroot : ∀ v ∈ W, Z.eval v = 0 := by
    intro v hv
    obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hv
    exact (hw ρ ((hmem _).1 hρ)).1
  have hdeg : Z.natDegree ≤ P.natDegree + 1 := step_natDegree_le h
  have hcard : Z.roots.card = Z.natDegree := splits_of_roots hZne W hWroot (hWcard ▸ hdeg)
  have hWle : W.val ≤ Z.roots := (Multiset.le_iff_subset W.nodup).2 fun v hv =>
    (mem_roots hZne).2 (hWroot v hv)
  have hge : P.natDegree ≤ Z.natDegree := by
    rw [← hWcard, ← hcard]
    exact Multiset.card_le_card hWle
  -- the zero of `Z` to the left of all zeros of `P`
  have extra : Z.natDegree = P.natDegree + 1 → ∀ hne : S.Nonempty,
      ∃ z, Z.roots = z ::ₘ W.val ∧ z < S.min' hne := by
    intro htop hne
    obtain ⟨z, hz⟩ : ∃ z, Z.roots = W.val + {z} := by
      have h1 : (Z.roots - W.val).card = 1 := by
        rw [Multiset.card_sub hWle, hcard, htop, ← card_def, hWcard]
        omega
      obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 h1
      exact ⟨z, by rw [← hz, add_tsub_cancel_of_le hWle]⟩
    rw [add_comm, Multiset.singleton_add] at hz
    refine ⟨z, hz, ?_⟩
    set r := S.min' hne with hr
    have hrS : r ∈ S := S.min'_mem hne
    have hrr : r ∈ P.roots := (hmem _).1 hrS
    have hrN : N P r + 1 = P.natDegree := by
      have e : P.roots = r ::ₘ Multiset.filter (r < ·) P.roots := by
        refine (Multiset.Nodup.ext h.nodup ?_).2 fun τ => ?_
        · rw [Multiset.nodup_cons]
          exact ⟨fun hc => lt_irrefl _ (Multiset.mem_filter.1 hc).2, h.nodup.filter _⟩
        rw [Multiset.mem_cons, Multiset.mem_filter]
        constructor
        · intro hτ
          rcases (S.min'_le τ ((hmem _).2 hτ)).lt_or_eq with h1 | h1
          · exact Or.inr ⟨hτ, h1⟩
          · exact Or.inl h1.symm
        · rintro (rfl | ⟨hτ, -⟩)
          · exact hrr
          · exact hτ
      rw [← h.card, N, Multiset.countP_eq_card_filter]
      conv_rhs => rw [e]
      rw [Multiset.card_cons]
    -- a point at or below `r`, below all of `W`, where the sign of `Z` is known
    obtain ⟨p, hpr, hpW, hps⟩ : ∃ p, p ≤ r ∧ (∀ ρ ∈ S, p < w ρ) ∧
        0 < (-1 : ℝ) ^ P.natDegree * Z.eval p := by
      rcases (h.root_nonpos hrr).lt_or_eq with hr0 | hr0
      · refine ⟨r, le_rfl, fun ρ hρ => ?_, ?_⟩
        · exact ((hw r hrr).2.2.2.1 hr0).trans_le <| by
            rcases (S.min'_le ρ hρ).lt_or_eq with h1 | h1
            · exact (wmono r hrS ρ hρ h1).le
            · rw [← hr] at h1; rw [← h1]
        · rw [← hrN]
          exact sign_step_root h hrr hr0
      · have hall : ∀ ρ ∈ S, ρ = 0 := fun ρ hρ => le_antisymm
          (h.root_nonpos ((hmem _).1 hρ)) (hr0 ▸ S.min'_le ρ hρ)
        have h1 : P.natDegree = 1 := by
          have : S = {r} := eq_singleton_iff_unique_mem.2
            ⟨hrS, fun ρ hρ => by rw [hall ρ hρ, hr0]⟩
          rw [← hScard, this, card_singleton]
        have hP0 : P.eval 0 = 0 := by
          have h' : P.eval r = 0 := (mem_roots'.1 hrr).2
          rwa [hr0] at h'
        obtain ⟨c, -, hc0, hcZ⟩ := step_neg_near (d := d) h ha hP0 (show (-1:ℝ) < 0 by norm_num)
        refine ⟨c, hr0 ▸ hc0.le, fun ρ hρ => ?_, ?_⟩
        · have := (hw ρ ((hmem _).1 hρ)).2.1
          rw [hall ρ hρ] at this ⊢
          exact hc0.trans_le this
        · rw [h1, pow_one]
          linarith [show Z.eval c < 0 from hcZ]
    have hZs : Z.Splits := splits_iff_card_roots.2 hcard
    have hZl : 0 < Z.leadingCoeff :=
      lt_of_le_of_ne (step_nonneg h.nonneg ha hd _) (Ne.symm (leadingCoeff_ne_zero.2 hZne))
    have hZp : Z.eval p ≠ 0 := fun e => by rw [e, mul_zero] at hps; exact lt_irrefl _ hps
    have hsign := sign_eval hZs hZl hZp
    have hNW : Multiset.countP (p < ·) W.val = P.natDegree := by
      rw [← hWcard, card_def]
      refine Multiset.countP_eq_card.2 fun v hv => ?_
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hv
      exact hpW ρ hρ
    have hzp : z < p := by
      by_contra hc
      have hc' : p < z := (not_lt.1 hc).lt_of_ne fun e => hZp (by
        have : z ∈ Z.roots := by rw [hz]; exact Multiset.mem_cons_self _ _
        rw [e]; exact (mem_roots'.1 this).2)
      rw [N, hz, Multiset.countP_cons_of_pos _ hc', hNW, pow_succ] at hsign
      linarith
    exact hzp.trans_le hpr
  have hnodup : Z.roots.Nodup := by
    rcases hge.lt_or_eq with hlt | heq
    · have htop : Z.natDegree = P.natDegree + 1 := by omega
      by_cases hne : S.Nonempty
      · obtain ⟨z, hz, hzr⟩ := extra htop hne
        rw [hz, Multiset.nodup_cons]
        refine ⟨fun hc => ?_, W.nodup⟩
        obtain ⟨ρ, hρ, e⟩ := mem_image.1 (show z ∈ W from hc)
        have h1 := (hw ρ ((hmem _).1 hρ)).2.1
        have h2 := S.min'_le ρ hρ
        linarith
      · have h1 : Z.roots.card ≤ 1 := by
          rw [hcard, htop, ← hScard, not_nonempty_iff_eq_empty.1 hne, card_empty]
        rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h2 | h2
        · rw [Multiset.card_eq_zero.1 h2]; exact Multiset.nodup_zero
        · obtain ⟨z, hz⟩ := Multiset.card_eq_one.1 h2
          rw [hz]; exact Multiset.nodup_singleton z
    · have : W.val = Z.roots := Multiset.eq_of_le_of_card_le hWle
        (by rw [hcard, ← heq, ← card_def, hWcard])
      rw [← this]
      exact W.nodup
  have hgood : Good Z := ⟨hZne, step_nonneg h.nonneg ha hd, hcard, hnodup⟩
  refine ⟨hgood, fun x => ?_⟩
  have hNP : N P x = (S.filter (x < ·)).card := by
    rw [N, Multiset.countP_eq_card_filter, ← hSv, ← filter_val]
    rfl
  constructor
  · have hsub : ((S.filter (x < ·)).image w).val ≤ Z.roots.filter (x < ·) := by
      refine (Multiset.le_iff_subset (Finset.nodup _)).2 fun v hv => ?_
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 (show v ∈ (S.filter (x < ·)).image w from hv)
      obtain ⟨hρS, hx⟩ := mem_filter.1 hρ
      refine Multiset.mem_filter.2 ⟨(mem_roots hZne).2 (hw ρ ((hmem _).1 hρS)).1, ?_⟩
      exact hx.trans_le (hw ρ ((hmem _).1 hρS)).2.1
    have := Multiset.card_le_card hsub
    rw [← card_def, card_image_of_injOn (winj.mono (filter_subset _ _))] at this
    rw [hNP, N, Multiset.countP_eq_card_filter]
    exact this
  · set B := S.filter fun ρ => ¬ x < ρ with hB
    have hsplit : (S.filter (x < ·)).card + B.card = S.card := card_filter_add_card_filter_not _
    have hZsplit : N Z x + Z.roots.countP (fun r => ¬ x < r) = Z.natDegree := by
      rw [N, ← Multiset.card_eq_countP_add_countP, hcard]
    have low : ∀ V : Finset ℝ, (∀ v ∈ V, Z.eval v = 0 ∧ v ≤ x) →
        V.card ≤ Z.roots.countP (fun r => ¬ x < r) := by
      intro V hV
      have : V.val ≤ Z.roots.filter (fun r => ¬ x < r) := (Multiset.le_iff_subset V.nodup).2
        fun v hv => Multiset.mem_filter.2 ⟨(mem_roots hZne).2 (hV v hv).1, not_lt.2 (hV v hv).2⟩
      rw [Multiset.countP_eq_card_filter]
      exact Multiset.card_le_card this
    by_cases hBne : B.Nonempty
    swap
    · rw [not_nonempty_iff_eq_empty.1 hBne, card_empty, add_zero] at hsplit
      omega
    set top := B.max' hBne with htopd
    have htopB := mem_filter.1 (B.max'_mem hBne)
    have hrest : ∀ ρ ∈ B.erase top, w ρ < x := by
      intro ρ hρ
      obtain ⟨hne', hρB⟩ := mem_erase.1 hρ
      have hlt : ρ < top := (B.le_max' ρ hρB).lt_of_ne hne'
      have h1 := (hw ρ ((hmem _).1 (mem_filter.1 hρB).1)).2.2.2.2 top ((hmem _).1 htopB.1) hlt
      exact h1.trans_le (not_lt.1 htopB.2)
    have hBcard : (B.erase top).card + 1 = B.card := card_erase_add_one (B.max'_mem hBne)
    have himg : ((B.erase top).image w).card = (B.erase top).card :=
      card_image_of_injOn (winj.mono ((erase_subset _ _).trans (filter_subset _ _)))
    have himgr : ∀ v ∈ (B.erase top).image w, Z.eval v = 0 ∧ v ≤ x := by
      intro v hv
      obtain ⟨ρ, hρ, rfl⟩ := mem_image.1 hv
      have hρS := (mem_filter.1 (mem_of_mem_erase hρ)).1
      exact ⟨(hw ρ ((hmem _).1 hρS)).1, (hrest ρ hρ).le⟩
    rcases hge.lt_or_eq with hlt | heq
    swap
    · have := low _ himgr
      omega
    have htop : Z.natDegree = P.natDegree + 1 := by omega
    have hSne : S.Nonempty := hBne.mono (filter_subset _ _)
    obtain ⟨z, hz, hzr⟩ := extra htop hSne
    have hzroot : z ∈ Z.roots := by rw [hz]; exact Multiset.mem_cons_self _ _
    have hzx : z ≤ x := by
      have h1 := S.min'_le top htopB.1
      linarith [not_lt.1 htopB.2]
    have hznot : z ∉ (B.erase top).image w := by
      intro hc
      obtain ⟨ρ, hρ, e⟩ := mem_image.1 hc
      have hρS := (mem_filter.1 (mem_of_mem_erase hρ)).1
      have h1 := (hw ρ ((hmem _).1 hρS)).2.1
      have h2 := S.min'_le ρ hρS
      linarith
    have := low (insert z ((B.erase top).image w)) fun v hv => by
      rcases mem_insert.1 hv with rfl | hv
      · exact ⟨(mem_roots'.1 hzroot).2, hzx⟩
      · exact himgr v hv
    rw [card_insert_of_notMem hznot, himg] at this
    omega

/-- a larger shift gives at most as many zeros above any negative point -/
theorem step_mono {a' : ℝ} (h : Good P) (ha : 0 ≤ a) (haa : a ≤ a')
    (hd : (P.natDegree : ℝ) + a' ≤ d + 1) {x : ℝ} (hx : x < 0) :
    N (step d a' P) x ≤ N (step d a P) x := by
  have hd0 : (P.natDegree : ℝ) + a ≤ d + 1 := by linarith
  obtain ⟨g, hN⟩ := step_good h ha hd0
  obtain ⟨g', hN'⟩ := step_good h (ha.trans haa) hd
  have main : ∀ y < 0, (step d a' P).eval y ≠ 0 → ((step d a P) * P).eval y ≠ 0 →
      N (step d a' P) y ≤ N (step d a P) y + 0 := by
    intro y hy h1 h2
    rw [eval_mul, mul_ne_zero_iff] at h2
    obtain ⟨h2, h3⟩ := h2
    have s0 := sign_eval h.splits h.lc_pos h3
    have s1 := sign_eval g.splits g.lc_pos h2
    have s2 := sign_eval g'.splits g'.lc_pos h1
    have mono : (-1 : ℝ) ^ (N P y) * (step d a P).eval y ≤
        (-1 : ℝ) ^ (N P y) * (step d a' P).eval y := by
      have e : (step d a' P).eval y = (step d a P).eval y + (a' - a) * (1 - y) * P.eval y := by
        rw [eval_step, eval_step]; ring
      have : 0 ≤ (a' - a) * (1 - y) * ((-1 : ℝ) ^ (N P y) * P.eval y) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) s0.le
      rw [e]
      linear_combination this
    have b := hN y
    have b' := hN' y
    by_contra hc
    have e1 : N (step d a P) y = N P y := by omega
    have e2 : N (step d a' P) y = N P y + 1 := by omega
    rw [e1] at s1
    rw [e2, pow_succ] at s2
    linarith
  obtain ⟨y, hxy, hy0, e1, e2, e3, e4⟩ := exists_right (step d a' P) ((step d a P) * P) x hx
  have e5 : N (step d a P) y = N (step d a P) x := by
    obtain ⟨g0ne, pne⟩ := And.intro g.ne h.ne
    have split : ∀ z, N ((step d a P) * P) z = N (step d a P) z + N P z := fun z => by
      rw [N, N, N, roots_mul (mul_ne_zero g0ne pne), Multiset.countP_add]
    have mono : ∀ R : ℝ[X], N R y ≤ N R x := fun R => by
      rw [N, N, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
      refine Multiset.card_le_card (Multiset.monotone_filter_right _ fun r hr => ?_)
      exact lt_trans hxy hr
    have h1 := mono (step d a P)
    have h2 := mono P
    rw [split, split] at e2
    omega
  have ne : ∀ R : ℝ[X], R ≠ 0 → R.roots.countP (· = y) = 0 → R.eval y ≠ 0 := by
    intro R hR hc he
    exact Multiset.countP_eq_zero.1 hc y ((mem_roots hR).2 he) rfl
  rw [← e1, ← e5]
  exact main y hy0 (ne _ g'.ne e3) (ne _ (mul_ne_zero g.ne h.ne) e4)

/-! ### The generating polynomials of multisets -/

/-- the values `∏ (m + b)` -/
def fval (b : Multiset ℝ) (m : ℕ) : ℝ := (b.map fun a => (m : ℝ) + a).prod

/-- `P = (1-t)^(n+1) ∑ ∏(m+b) t^m` -/
def IsW (β : Multiset ℝ) (P : ℝ[X]) : Prop :=
  (P : PowerSeries ℝ) = (1 - PowerSeries.X) ^ (β.card + 1) * PowerSeries.mk (fval β)

theorem IsW.unique {β : Multiset ℝ} {P Q : ℝ[X]} (h : IsW β P) (h' : IsW β Q) : P = Q :=
  Polynomial.coe_inj.1 (h.trans h'.symm)

theorem isW_zero : IsW 0 1 := by
  unfold IsW
  rw [Polynomial.coe_one, Multiset.card_zero, zero_add, pow_one]
  have : PowerSeries.mk (fval 0) = PowerSeries.mk 1 := by
    congr 1
  rw [this, mul_comm, PowerSeries.mk_one_mul_one_sub_eq_one]

theorem IsW.cons {β : Multiset ℝ} {P : ℝ[X]} (h : IsW β P) (a : ℝ) :
    IsW (a ::ₘ β) (step β.card a P) := by
  unfold IsW at h ⊢
  set S := PowerSeries.mk (fval β) with hS
  have hmk : PowerSeries.mk (fval (a ::ₘ β)) =
      PowerSeries.C a * S + PowerSeries.X * PowerSeries.derivative S := by
    ext m
    have e : fval (a ::ₘ β) m = ((m:ℝ) + a) * fval β m := by simp [fval]
    rw [PowerSeries.coeff_mk, e, map_add, PowerSeries.coeff_C_mul]
    cases m with
    | zero => simp [hS]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [hS, PowerSeries.coeff_mk]
      push_cast
      ring
  have hD : (derivative P : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ (β.card + 1) * PowerSeries.derivative S -
        (β.card + 1 : PowerSeries ℝ) * (1 - PowerSeries.X) ^ β.card * S := by
    rw [← PowerSeries.derivative_coe, h, Derivation.leibniz, PowerSeries.derivative_pow]
    simp only [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X, smul_eq_mul]
    push_cast
    ring
  have hC : ((C (β.card + 1 : ℝ) : ℝ[X]) : PowerSeries ℝ) = (β.card + 1 : PowerSeries ℝ) := by
    rw [Polynomial.coe_C]
    simp [map_add, map_natCast]
  rw [step, Multiset.card_cons, hmk]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, hD, h, hC, Polynomial.coe_C]
  ring

/-! ### The class of multisets -/

/-- `{1, …, L}` -/
def base (L : ℕ) : Multiset ℝ := (Multiset.range L).map fun i : ℕ => (i:ℝ) + 1

theorem base_succ (L : ℕ) : base (L + 1) = ((L:ℝ) + 1) ::ₘ base L := by
  rw [base, Multiset.range_succ, Multiset.map_cons]
  rfl

theorem card_base (L : ℕ) : (base L).card = L := by simp [base]

theorem base_good (L : ℕ) : ∃ P, IsW (base L) P ∧ Good P ∧ P.natDegree = 0 := by
  induction L with
  | zero =>
    refine ⟨1, isW_zero, ⟨one_ne_zero, fun i => ?_, by simp, by simp⟩, natDegree_one⟩
    rw [coeff_one]
    split <;> norm_num
  | succ L ih =>
    obtain ⟨P, hW, hg, hd⟩ := ih
    obtain ⟨c, hc⟩ := natDegree_eq_zero.1 hd
    have hc0 : 0 < c := by
      have := hg.lc_pos
      rwa [← hc, leadingCoeff_C] at this
    have e : step L ((L:ℝ) + 1) P = C (((L:ℝ) + 1) * c) := by
      rw [step, ← hc, derivative_C]
      simp only [map_mul, map_add]
      ring
    have hW' := hW.cons ((L:ℝ) + 1)
    rw [card_base, e, ← base_succ] at hW'
    have hpos : (0:ℝ) < ((L:ℝ) + 1) * c := mul_pos (by positivity) hc0
    refine ⟨_, hW', ⟨C_ne_zero.2 hpos.ne', fun i => ?_, by rw [roots_C, natDegree_C, Multiset.card_zero],
      by rw [roots_C]; exact Multiset.nodup_zero⟩, natDegree_C _⟩
    rw [coeff_C]
    split
    · exact hpos.le
    · exact le_rfl

/-- the multisets `{1..L} + R` with `R` in `[0, L+1]` have good generating polynomials -/
theorem class_good (L : ℕ) (R : Multiset ℝ) (hR : ∀ a ∈ R, 0 ≤ a ∧ a ≤ (L:ℝ) + 1) :
    ∃ P, IsW (base L + R) P ∧ Good P ∧ P.natDegree + L ≤ (base L + R).card := by
  induction R using Multiset.induction with
  | empty =>
    obtain ⟨P, h1, h2, h3⟩ := base_good L
    exact ⟨P, by rwa [add_zero], h2, by rw [add_zero, card_base, h3, zero_add]⟩
  | cons a R ih =>
    obtain ⟨P, hW, hg, hd⟩ := ih fun b hb => hR b (Multiset.mem_cons_of_mem hb)
    obtain ⟨ha0, ha1⟩ := hR a (Multiset.mem_cons_self _ _)
    have hda : (P.natDegree : ℝ) + a ≤ (base L + R).card + 1 := by
      have : ((P.natDegree + L : ℕ) : ℝ) ≤ (base L + R).card := by exact_mod_cast hd
      push_cast at this
      linarith
    obtain ⟨g, -⟩ := step_good hg ha0 hda
    have e : base L + a ::ₘ R = a ::ₘ (base L + R) := Multiset.add_cons _ _ _
    refine ⟨_, e ▸ hW.cons a, g, ?_⟩
    have := step_natDegree_le (d := (base L + R).card) (a := a) hg
    rw [e, Multiset.card_cons]
    omega

/-- the zero count of the generating polynomial of `β` (the polynomial is unique) -/
def Le (β γ : Multiset ℝ) (x : ℝ) : Prop := ∀ P Q, IsW β P → IsW γ Q → N P x ≤ N Q x

/-- raising one element does not increase the number of zeros above `x` -/
theorem raise_one (L : ℕ) (R : Multiset ℝ) (hR : ∀ a ∈ R, 0 ≤ a ∧ a ≤ (L:ℝ) + 1) {a a' : ℝ}
    (ha : 0 ≤ a) (haa : a ≤ a') (ha' : a' ≤ (L:ℝ) + 1) {x : ℝ} (hx : x < 0) :
    Le (a' ::ₘ (base L + R)) (a ::ₘ (base L + R)) x := by
  intro P Q hP hQ
  obtain ⟨X, hW, hg, hd⟩ := class_good L R hR
  have hda : (X.natDegree : ℝ) + a' ≤ (base L + R).card + 1 := by
    have : ((X.natDegree + L : ℕ) : ℝ) ≤ (base L + R).card := by exact_mod_cast hd
    push_cast at this
    linarith
  rw [hP.unique (hW.cons a'), hQ.unique (hW.cons a)]
  exact step_mono hg ha haa hda hx

/-- **Lemma 3.2** (raising an element). `R` in `[0, L+1]`, `0 ≤ a ≤ a' ≤ L+1`: both polynomials of
`{1..L} + R + a`, `{1..L} + R + a'` have nonnegative coefficients and real (simple) zeros, and they
interleave: above every negative `x` the raised one has at most as many zeros, and at most one fewer. -/
theorem raise_interlace (L : ℕ) (R : Multiset ℝ) (hR : ∀ a ∈ R, 0 ≤ a ∧ a ≤ (L:ℝ) + 1) {a a' : ℝ}
    (ha : 0 ≤ a) (haa : a ≤ a') (ha' : a' ≤ (L:ℝ) + 1) :
    ∃ P Q, IsW (a ::ₘ (base L + R)) P ∧ IsW (a' ::ₘ (base L + R)) Q ∧ Good P ∧ Good Q ∧
      ∀ x < 0, N Q x ≤ N P x ∧ N P x ≤ N Q x + 1 := by
  obtain ⟨X, hW, hg, hd⟩ := class_good L R hR
  have hda : (X.natDegree : ℝ) + a' ≤ (base L + R).card + 1 := by
    have : ((X.natDegree + L : ℕ) : ℝ) ≤ (base L + R).card := by exact_mod_cast hd
    push_cast at this
    linarith
  have hda0 : (X.natDegree : ℝ) + a ≤ (base L + R).card + 1 := by linarith
  obtain ⟨g, hN⟩ := step_good hg ha hda0
  obtain ⟨g', hN'⟩ := step_good hg (ha.trans haa) hda
  refine ⟨_, _, hW.cons a, hW.cons a', g, g', fun x hx => ⟨step_mono hg ha haa hda hx, ?_⟩⟩
  have := (hN x).2
  have := (hN' x).1
  omega

/-! ### Domination of multisets -/

/-- `β` is dominated by `γ`: the same size, and at least as many elements above every point -/
def Dom (β γ : Multiset ℝ) : Prop :=
  β.card = γ.card ∧ ∀ y : ℝ, β.countP (y < ·) ≤ γ.countP (y < ·)

theorem exists_max (s : Multiset ℝ) (hs : s ≠ 0) : ∃ a ∈ s, ∀ b ∈ s, b ≤ a := by
  have hne : s.toFinset.Nonempty := by
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hs
    exact ⟨a, Multiset.mem_toFinset.2 ha⟩
  exact ⟨_, Multiset.mem_toFinset.1 (s.toFinset.max'_mem hne),
    fun b hb => s.toFinset.le_max' b (Multiset.mem_toFinset.2 hb)⟩

/-- removing a largest element `u` of the smaller and any `v ≥ u` of the larger keeps domination -/
theorem Dom.erase {s t : Multiset ℝ} {u v : ℝ} (h : Dom (u ::ₘ s) (v ::ₘ t))
    (hu : ∀ b ∈ s, b ≤ u) (huv : u ≤ v) : Dom s t := by
  refine ⟨by simpa using h.1, fun y => ?_⟩
  by_cases hy : y < u
  · have := h.2 y
    rw [Multiset.countP_cons_of_pos _ hy, Multiset.countP_cons_of_pos _ (hy.trans_le huv)] at this
    exact Nat.le_of_add_le_add_right this
  · have : s.countP (y < ·) = 0 := Multiset.countP_eq_zero.2 fun b hb hc =>
      hy (hc.trans_le (hu b hb))
    omega

/-- raising many elements does not increase the number of zeros above `x` -/
theorem raise_many (L : ℕ) (V V' S : Multiset ℝ) (h : Dom V V')
    (hS : ∀ a ∈ S, 0 ≤ a ∧ a ≤ (L:ℝ) + 1) (hV : ∀ a ∈ V, 0 ≤ a ∧ a ≤ (L:ℝ) + 1)
    (hV' : ∀ a ∈ V', 0 ≤ a ∧ a ≤ (L:ℝ) + 1) {x : ℝ} (hx : x < 0) :
    Le (base L + S + V') (base L + S + V) x := by
  induction hn : V.card generalizing V V' S with
  | zero =>
    have h0 : V = 0 := Multiset.card_eq_zero.1 hn
    have h0' : V' = 0 := Multiset.card_eq_zero.1 (h.1 ▸ hn)
    subst h0 h0'
    intro P Q hP hQ
    rw [hP.unique hQ]
  | succ n ih =>
    have hV0 : V ≠ 0 := by rintro rfl; simp at hn
    have hV0' : V' ≠ 0 := by
      rintro rfl
      exact hV0 (Multiset.card_eq_zero.1 h.1)
    obtain ⟨u, hu, humax⟩ := exists_max V hV0
    obtain ⟨v, hv, hvmax⟩ := exists_max V' hV0'
    obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hu
    obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem hv
    have huv : u ≤ v := by
      by_contra hc
      have h1 := h.2 v
      have h2 : (v ::ₘ t).countP (v < ·) = 0 := Multiset.countP_eq_zero.2 fun b hb hc' =>
        absurd (hvmax b hb) (not_le.2 hc')
      rw [Multiset.countP_cons_of_pos _ (not_le.1 hc), h2] at h1
      omega
    have hd : Dom s t := h.erase (fun b hb => humax b (Multiset.mem_cons_of_mem hb)) huv
    have hsR : ∀ a ∈ s, 0 ≤ a ∧ a ≤ (L:ℝ) + 1 := fun a ha => hV a (Multiset.mem_cons_of_mem ha)
    have htR : ∀ a ∈ t, 0 ≤ a ∧ a ≤ (L:ℝ) + 1 := fun a ha => hV' a (Multiset.mem_cons_of_mem ha)
    have hvR := hV' v (Multiset.mem_cons_self _ _)
    have huR := hV u (Multiset.mem_cons_self _ _)
    have hS' : ∀ a ∈ v ::ₘ S, 0 ≤ a ∧ a ≤ (L:ℝ) + 1 := fun a ha => by
      rcases Multiset.mem_cons.1 ha with rfl | ha
      exacts [hvR, hS a ha]
    have h1 := ih s t (v ::ₘ S) hd hS' hsR htR (by simpa using hn)
    have h2 := raise_one L (S + s) (fun a ha => by
      rcases Multiset.mem_add.1 ha with ha | ha
      exacts [hS a ha, hsR a ha]) huR.1 huv hvR.2 hx
    have e1 : base L + (v ::ₘ S) + t = base L + S + (v ::ₘ t) := by
      simp only [Multiset.add_cons, Multiset.cons_add]
    have e2 : base L + (v ::ₘ S) + s = v ::ₘ (base L + (S + s)) := by
      simp only [Multiset.add_cons, Multiset.cons_add, add_assoc]
    have e3 : base L + S + (u ::ₘ s) = u ::ₘ (base L + (S + s)) := by
      simp only [Multiset.add_cons, add_assoc]
    rw [e1, e2] at h1
    rw [e3]
    intro P Q hP hQ
    obtain ⟨M, hM, -, -⟩ := class_good L (v ::ₘ (S + s)) fun a ha => by
      rcases Multiset.mem_cons.1 ha with rfl | ha
      · exact hvR
      rcases Multiset.mem_add.1 ha with ha | ha
      exacts [hS a ha, hsR a ha]
    rw [Multiset.add_cons] at hM
    exact (h1 P M hP hM).trans (h2 M Q hM hQ)

/-! ### The box lemma -/

/-- a combination with weakly alternating signs at the zeros of a split polynomial splits -/
theorem splits_of_alternating (W : Finset ℝ) (F : ℝ[X]) (hd : F.natDegree ≤ W.card)
    (hs : ∀ r ∈ W, 0 ≤ (-1 : ℝ) ^ (W.filter (r < ·)).card * F.eval r) : F.Splits := by
  induction hn : W.card generalizing W F with
  | zero =>
    exact Splits.of_natDegree_le_one (by omega)
  | succ n ih =>
    by_cases hF : F = 0
    · rw [hF]; exact Splits.zero
    by_cases hz : ∃ r ∈ W, F.eval r = 0
    · obtain ⟨r, hr, he⟩ := hz
      obtain ⟨U, hU⟩ := dvd_iff_isRoot.2 (show F.IsRoot r from he)
      have hU0 : U ≠ 0 := by rintro rfl; exact hF (by simpa using hU)
      have hUd : U.natDegree ≤ n := by
        have : F.natDegree = U.natDegree + 1 := by
          rw [hU, natDegree_mul (X_sub_C_ne_zero r) hU0, natDegree_X_sub_C, add_comm]
        omega
      have hcard : (W.erase r).card = n := by rw [card_erase_of_mem hr]; omega
      rw [hU]
      refine (Splits.X_sub_C r).mul (ih (W.erase r) U (hcard ▸ hUd) (fun σ hσ => ?_) hcard)
      obtain ⟨hne, hσW⟩ := mem_erase.1 hσ
      have h1 := hs σ hσW
      rw [hU, eval_mul, eval_sub, eval_X, eval_C] at h1
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have e : (W.filter (σ < ·)) = insert r ((W.erase r).filter (σ < ·)) := by
          ext τ
          simp only [mem_filter, mem_insert, mem_erase]
          constructor
          · rintro ⟨h1, h2⟩
            by_cases h3 : τ = r
            · exact Or.inl h3
            · exact Or.inr ⟨⟨h3, h1⟩, h2⟩
          · rintro (rfl | ⟨⟨-, h1⟩, h2⟩)
            exacts [⟨hr, hlt⟩, ⟨h1, h2⟩]
        rw [e, card_insert_of_notMem (by simp), pow_succ] at h1
        have h2 : 0 ≤ (r - σ) *
            ((-1 : ℝ) ^ ((W.erase r).filter (σ < ·)).card * U.eval σ) := by
          linear_combination h1
        exact nonneg_of_mul_nonneg_right h2 (sub_pos.2 hlt)
      · have e : (W.filter (σ < ·)) = (W.erase r).filter (σ < ·) := by
          rw [filter_erase, Finset.erase_eq_of_notMem]
          exact fun h => absurd (mem_filter.1 h).2 (not_lt.2 hgt.le)
        rw [e] at h1
        have h2 : 0 ≤ (σ - r) *
            ((-1 : ℝ) ^ ((W.erase r).filter (σ < ·)).card * U.eval σ) := by
          linear_combination h1
        exact nonneg_of_mul_nonneg_right h2 (sub_pos.2 hgt)
    · have hpos : ∀ r ∈ W, 0 < (-1 : ℝ) ^ (W.filter (r < ·)).card * F.eval r := fun r hr =>
        (hs r hr).lt_of_ne' (mul_ne_zero (pow_ne_zero _ (by norm_num)) fun e => hz ⟨r, hr, e⟩)
      have next : ∀ r ∈ W.filter (fun r => ∃ σ ∈ W, r < σ), ∃ w, F.eval w = 0 ∧ r < w ∧
          ∀ σ ∈ W, r < σ → w < σ := by
        intro r hr
        obtain ⟨hrW, σ₀, hσ₀, h₀⟩ := mem_filter.1 hr
        have hne : (W.filter (r < ·)).Nonempty := ⟨σ₀, mem_filter.2 ⟨hσ₀, h₀⟩⟩
        set σ := (W.filter (r < ·)).min' hne with hσ
        have hσm := mem_filter.1 ((W.filter (r < ·)).min'_mem hne)
        have hmin : ∀ τ ∈ W, r < τ → σ ≤ τ := fun τ hτ hc =>
          (W.filter (r < ·)).min'_le τ (mem_filter.2 ⟨hτ, hc⟩)
        have hN : (W.filter (r < ·)).card = (W.filter (σ < ·)).card + 1 := by
          have e : W.filter (r < ·) = insert σ (W.filter (σ < ·)) := by
            ext τ
            simp only [mem_filter, mem_insert]
            constructor
            · rintro ⟨h1, h2⟩
              rcases (hmin τ h1 h2).lt_or_eq with h3 | h3
              · exact Or.inr ⟨h1, h3⟩
              · exact Or.inl h3.symm
            · rintro (rfl | ⟨h1, h2⟩)
              exacts [hσm, ⟨h1, hσm.2.trans h2⟩]
          rw [e, card_insert_of_notMem (by simp)]
        have h1 := hpos r hrW
        rw [hN] at h1
        obtain ⟨w, h2, h3, h4⟩ := root_between F hσm.2 _ h1 (hpos σ hσm.1)
        exact ⟨w, h4, h2, fun τ hτ hc => h3.trans_le (hmin τ hτ hc)⟩
      choose! w hw using next
      set I := W.filter (fun r => ∃ σ ∈ W, r < σ) with hI
      have winj : Set.InjOn w I := by
        have mono : ∀ r ∈ I, ∀ σ ∈ I, r < σ → w r < w σ := fun r hr σ hσ hc =>
          ((hw r hr).2.2 σ (mem_filter.1 hσ).1 hc).trans (hw σ hσ).2.1
        intro r hr σ hσ e
        rcases lt_trichotomy r σ with hc | hc | hc
        · exact absurd e (mono r hr σ hσ hc).ne
        · exact hc
        · exact absurd e (mono σ hσ r hr hc).ne'
      have hIcard : n ≤ I.card := by
        have hne : W.Nonempty := card_pos.1 (by omega)
        have : W.erase (W.max' hne) ⊆ I := fun r hr => by
          obtain ⟨h1, h2⟩ := mem_erase.1 hr
          exact mem_filter.2 ⟨h2, _, W.max'_mem hne, (W.le_max' r h2).lt_of_ne h1⟩
        have := card_le_card this
        rw [card_erase_of_mem (W.max'_mem hne)] at this
        omega
      refine splits_iff_card_roots.2 (splits_of_roots hF (I.image w) (fun v hv => ?_) ?_)
      · obtain ⟨r, hr, rfl⟩ := mem_image.1 hv
        exact (hw r hr).1
      · rw [card_image_of_injOn winj]
        omega

theorem countP_le_of_forall₂ {l l' : List ℝ} (h : List.Forall₂ (fun x y => x ≤ y) l l') (y : ℝ) :
    l.countP (fun a => decide (y < a)) ≤ l'.countP (fun a => decide (y < a)) := by
  induction h with
  | nil => simp
  | @cons a b l₁ l₂ hab _ ih =>
    simp only [List.countP_cons, decide_eq_true_eq]
    by_cases ha : y < a
    · rw [ite_eq_left ha, ite_eq_left (ha.trans_le hab)]
      omega
    · rw [ite_eq_right ha]
      split <;> omega

theorem dom_of_sorted {β γ : Multiset ℝ}
    (h : List.Forall₂ (fun x y => x ≤ y) (β.sort (· ≤ ·)) (γ.sort (· ≤ ·))) : Dom β γ := by
  refine ⟨?_, fun y => ?_⟩
  · have := h.length_eq
    rwa [Multiset.length_sort, Multiset.length_sort] at this
  · have := countP_le_of_forall₂ h y
    rwa [← Multiset.coe_countP, ← Multiset.coe_countP, Multiset.sort_eq, Multiset.sort_eq] at this

theorem base_le_of_mem {L : ℕ} {b : Multiset ℝ} (h : ∀ a : ℕ, 1 ≤ a → a ≤ L → (a : ℝ) ∈ b) :
    ∃ V, b = base L + V := by
  have hn : (base L).Nodup := (Multiset.nodup_range L).map fun i j e => by
    simpa using e
  have : base L ≤ b := (Multiset.le_iff_subset hn).2 fun x hx => by
    obtain ⟨i, hi, rfl⟩ := Multiset.mem_map.1 hx
    have := h (i + 1) (by omega) (Multiset.mem_range.1 hi)
    push_cast at this
    exact this
  exact Multiset.le_iff_exists_add.1 this

/-- admissible for the box lemma with parameter `L` -/
def Adm (L n : ℕ) (b : Multiset ℝ) : Prop :=
  b.card = n ∧ (∀ a ∈ b, 1 ≤ a ∧ a ≤ L + 1) ∧ ∀ a : ℕ, 1 ≤ a → a ≤ L → (a : ℝ) ∈ b

/-- the facts behind the box lemma: the common multiset has a good polynomial `W₀`, and every
nonnegative combination has weakly alternating signs at the zeros of `W₀` -/
theorem box_data {ι : Type*} (L n : ℕ) (hL : 1 ≤ L) (b₀ : Multiset ℝ) (B : Finset ι)
    (β : ι → Multiset ℝ) (c : ι → ℝ) (hc : ∀ b ∈ B, 0 ≤ c b) (h₀ : Adm L n b₀)
    (hB : ∀ b ∈ B, Adm L n (β b))
    (hlow : ∀ b ∈ B, Dom b₀ (β b)) (hup : ∀ b ∈ B, Dom (β b) (b₀.map (· + 1)))
    (W : ι → ℝ[X]) (hW : ∀ b ∈ B, IsW (β b) (W b)) :
    ∃ W₀ : ℝ[X], IsW b₀ W₀ ∧ Good W₀ ∧ (∀ b ∈ B, Good (W b)) ∧
      (∑ b ∈ B, C (c b) * W b).natDegree ≤ W₀.natDegree ∧
      ∀ r ∈ W₀.roots, 0 ≤ (-1 : ℝ) ^ (N W₀ r) * (∑ b ∈ B, C (c b) * W b).eval r := by
  obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
  obtain ⟨-, hb0r, hb0m⟩ := h₀
  obtain ⟨V, hV⟩ := base_le_of_mem hb0m
  have hVr : ∀ a ∈ V, 0 ≤ a ∧ a ≤ ((K+1 : ℕ):ℝ) + 1 := fun a ha => by
    have := hb0r a (by rw [hV]; exact Multiset.mem_add.2 (Or.inr ha))
    exact ⟨by linarith [this.1], this.2⟩
  obtain ⟨W₀, hW₀, g₀, -⟩ := class_good (K+1) V hVr
  rw [← hV] at hW₀
  -- each `W b` has almost the same zeros as `W₀`
  have main : ∀ b ∈ B, Good (W b) ∧ (W b).natDegree ≤ W₀.natDegree ∧
      ∀ x < 0, N (W b) x ≤ N W₀ x ∧ N W₀ x ≤ N (W b) x + 1 := by
    intro i hi
    obtain ⟨-, hbr, hbm⟩ := hB i hi
    have hlo := hlow i hi
    have hhi := hup i hi
    have hWi := hW i hi
    generalize W i = Wi at hWi ⊢
    generalize β i = b at hbr hbm hlo hhi hWi
    obtain ⟨V', hV'⟩ := base_le_of_mem hbm
    have hV'r : ∀ a ∈ V', 0 ≤ a ∧ a ≤ ((K+1 : ℕ):ℝ) + 1 := fun a ha => by
      have := hbr a (by rw [hV']; exact Multiset.mem_add.2 (Or.inr ha))
      exact ⟨by linarith [this.1], this.2⟩
    obtain ⟨P, hP, g, hPd⟩ := class_good (K+1) V' hV'r
    rw [← hV'] at hP
    have eP : Wi = P := hWi.unique hP
    rw [eP]
    have upper : ∀ x < 0, N P x ≤ N W₀ x := by
      intro x hx
      have hd : Dom V V' := by
        have := hlo
        rw [hV, hV'] at this
        refine ⟨by have := this.1; simpa using this, fun y => ?_⟩
        have := this.2 y
        rw [Multiset.countP_add, Multiset.countP_add] at this
        omega
      have := raise_many (K+1) V V' 0 hd (by simp) hVr hV'r hx P W₀
      rw [add_zero, ← hV', ← hV] at this
      exact this hP hW₀
    have lower : ∀ x < 0, N W₀ x ≤ N P x + 1 := by
      intro x hx
      -- `b - 1`
      set b' := b.map (· - 1) with hb'
      have h1b : (1:ℝ) ∈ b := by
        have := hbm 1 le_rfl (by omega)
        simpa using this
      have hb'0 : (0:ℝ) ∈ b' := Multiset.mem_map.2 ⟨1, h1b, by ring⟩
      have hPne : P ≠ 0 := g.ne
      have hW' : IsW b' (Polynomial.X * P) := by
        have hf : ∀ m, fval b' (m + 1) = fval b m := by
          intro m
          rw [fval, fval, hb', Multiset.map_map]
          congr 1
          refine Multiset.map_congr rfl fun a _ => ?_
          simp only [Function.comp, Nat.cast_add, Nat.cast_one]
          ring
        have hf0 : fval b' 0 = 0 := by
          refine Multiset.prod_eq_zero (Multiset.mem_map.2 ⟨0, hb'0, by simp⟩)
        have hmk : PowerSeries.mk (fval b') = PowerSeries.X * PowerSeries.mk (fval b) := by
          ext m
          cases m with
          | zero => simp [hf0]
          | succ k => rw [PowerSeries.coeff_succ_X_mul]; simp [hf]
        unfold IsW at hP ⊢
        rw [Polynomial.coe_mul, Polynomial.coe_X, hP, hmk, hb', Multiset.card_map]
        ring
      have hN' : N (Polynomial.X * P) x = N P x + 1 := by
        rw [N, N, roots_mul (mul_ne_zero X_ne_zero hPne), roots_X, Multiset.countP_add,
          add_comm, ← Multiset.cons_zero, Multiset.countP_cons_of_pos _ hx]
        simp
      -- remove `{1, …, K}` from `b - 1` and from `b₀`
      have hb'm : ∀ a : ℕ, 1 ≤ a → a ≤ K → (a : ℝ) ∈ b' := by
        intro a ha haK
        refine Multiset.mem_map.2 ⟨((a+1 : ℕ):ℝ), hbm (a+1) (by omega) (by omega), ?_⟩
        push_cast
        ring
      obtain ⟨U, hU⟩ := base_le_of_mem hb'm
      have hUr : ∀ a ∈ U, 0 ≤ a ∧ a ≤ (K:ℝ) + 1 := by
        intro a ha
        have : a ∈ b' := by rw [hU]; exact Multiset.mem_add.2 (Or.inr ha)
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 this
        have := hbr z hz
        push_cast at this
        exact ⟨by linarith [this.1], by linarith [this.2]⟩
      have hb0 : b₀ = base K + (((K:ℝ)+1) ::ₘ V) := by
        rw [hV, base_succ, Multiset.cons_add, Multiset.add_cons]
      have hdom : Dom U (((K:ℝ)+1) ::ₘ V) := by
        have h1 : Dom b' b₀ := by
          have h2 := hhi
          refine ⟨by have := h2.1; simpa [hb'] using this, fun y => ?_⟩
          have := h2.2 (y + 1)
          rw [Multiset.countP_map] at this
          rw [hb', Multiset.countP_map]
          rw [Multiset.countP_eq_card_filter] at this ⊢
          have e1 : b.filter (fun a => y < a - 1) = b.filter (fun a => y + 1 < a) :=
            Multiset.filter_congr fun a _ => by constructor <;> intro <;> linarith
          have e2 : b₀.filter (fun a => y + 1 < a + 1) = b₀.filter (fun a => y < a) :=
            Multiset.filter_congr fun a _ => by constructor <;> intro <;> linarith
          rw [e1]
          rwa [e2] at this
        rw [hU, hb0] at h1
        refine ⟨by
          have := h1.1
          simp only [Multiset.card_add, Multiset.card_cons, card_base] at this ⊢
          omega, fun y => ?_⟩
        have := h1.2 y
        rw [Multiset.countP_add, Multiset.countP_add] at this
        omega
      have hU0 : U ≠ 0 := by
        rintro rfl
        have := hdom.1
        simp at this
      obtain ⟨u, hu, humax⟩ := exists_max U hU0
      obtain ⟨s, hs⟩ := Multiset.exists_cons_of_mem hu
      have huK := (hUr u hu).2
      have hsr : ∀ a ∈ s, 0 ≤ a ∧ a ≤ (K:ℝ) + 1 := fun a ha =>
        hUr a (by rw [hs]; exact Multiset.mem_cons_of_mem ha)
      have hds : Dom s V := by
        rw [hs] at hdom
        exact hdom.erase (fun a ha => humax a (by rw [hs]; exact Multiset.mem_cons_of_mem ha)) huK
      have hK1 : ((K+1 : ℕ):ℝ) = (K:ℝ) + 1 := by push_cast; ring
      have hsr1 : ∀ a ∈ s, 0 ≤ a ∧ a ≤ ((K+1 : ℕ):ℝ) + 1 := fun a ha =>
        ⟨(hsr a ha).1, by have := (hsr a ha).2; rw [hK1]; linarith⟩
      have h1 := raise_many (K+1) s V 0 hds (by simp) hsr1 hVr hx
      rw [add_zero] at h1
      have h2 := raise_one K s hsr (hUr u hu).1 huK le_rfl hx
      have e : base (K+1) + s = ((K:ℝ)+1) ::ₘ (base K + s) := by
        rw [base_succ, Multiset.cons_add]
      have e' : u ::ₘ (base K + s) = b' := by rw [hU, hs, Multiset.add_cons]
      obtain ⟨M, hM, -, -⟩ := class_good (K+1) s hsr1
      rw [← hV] at h1
      have h3 := h1 W₀ M hW₀ hM
      rw [← e, e'] at h2
      have h4 := h2 M _ hM hW'
      omega
    refine ⟨g, ?_, fun x hx => ⟨upper x hx, lower x hx⟩⟩
    -- degrees: count the zeros above a point left of all zeros
    obtain ⟨m, hm⟩ := (P.roots.toFinset ∪ W₀.roots.toFinset ∪ {0}).bddBelow
    have hm0 : m ≤ 0 := hm (by simp)
    have full : ∀ R : ℝ[X], Good R →
        R.roots.toFinset ⊆ P.roots.toFinset ∪ W₀.roots.toFinset ∪ {0} → N R (m - 1) = R.natDegree := by
      intro R gR hR
      rw [N, ← gR.card]
      refine Multiset.countP_eq_card.2 fun r hr => ?_
      have := hm (mem_coe.2 (hR (Multiset.mem_toFinset.2 hr)))
      linarith
    have := upper (m - 1) (by linarith)
    rwa [full P g (subset_union_left.trans subset_union_left),
      full W₀ g₀ (subset_union_right.trans subset_union_left)] at this
  -- alternation at the zeros of `W₀`
  set S := W₀.roots.toFinset with hS
  have hSv : S.val = W₀.roots := by rw [hS, Multiset.toFinset_val, g₀.nodup.dedup]
  have hScard : S.card = W₀.natDegree := by rw [← g₀.card, ← hSv]; rfl
  refine ⟨W₀, hW₀, g₀, fun b hb => (main b hb).1, ?_, fun r hr0 => ?_⟩
  · refine natDegree_sum_le_of_forall_le _ _ fun b hb => ?_
    exact (natDegree_C_mul_le _ _).trans (main b hb).2.1
  have hr : r ∈ S := Multiset.mem_toFinset.2 hr0
  rw [eval_finsetSum, mul_sum]
  refine sum_nonneg fun b hb => ?_
  rw [eval_mul, eval_C, mul_left_comm]
  refine mul_nonneg (hc b hb) ?_
  obtain ⟨g, -, hN⟩ := main b hb
  by_cases he : (W b).eval r = 0
  · rw [he, mul_zero]
  have hkey : N (W b) r = N W₀ r := by
    have r0 : r ≤ 0 := g₀.root_nonpos hr0
    have rne : r ≠ 0 := by
      intro h
      -- at `0` both sides have no zero above
      have h1 : N W₀ 0 = 0 := Multiset.countP_eq_zero.2 fun z hz hzc =>
        absurd (g₀.root_nonpos hz) (not_le.2 hzc)
      have h2 : N (W b) 0 = 0 := Multiset.countP_eq_zero.2 fun z hz hzc =>
        absurd (g.root_nonpos hz) (not_le.2 hzc)
      have h3 : (W b).eval 0 = 0 := by
        have hb0' : (W₀).eval 0 = 0 := by
          have h' : W₀.eval r = 0 := (mem_roots'.1 hr0).2
          rwa [h] at h'
        -- `W₀` and `W b` take the values `∏ b` at `0`
        have val : ∀ (β : Multiset ℝ) (Q : ℝ[X]), IsW β Q → Q.eval 0 = fval β 0 := by
          intro β Q hQ
          rw [← coeff_zero_eq_eval_zero, ← Polynomial.coeff_coe,
            PowerSeries.coeff_zero_eq_constantCoeff_apply, hQ]
          simp
        have pos : ∀ β : Multiset ℝ, (∀ a ∈ β, 1 ≤ a) → 0 < fval β 0 := by
          intro β hβ
          refine Multiset.prod_induction (fun y => (0:ℝ) < y) _ (fun _ _ => mul_pos) one_pos
            fun y hy => ?_
          obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.1 hy
          have := hβ a ha
          push_cast
          linarith
        have := pos b₀ fun a ha => (hb0r a ha).1
        rw [← val b₀ W₀ hW₀, hb0'] at this
        exact absurd this (lt_irrefl _)
      exact he (h ▸ h3)
    have rneg : r < 0 := r0.lt_of_ne rne
    -- just right of `r`
    obtain ⟨y, hry, hy0, e1, e2, -, -⟩ := exists_right (W b) W₀ r rneg
    have hup' : N (W b) r ≤ N W₀ r := (hN r rneg).1
    -- just left of `r`
    obtain ⟨z, hzr, hz⟩ : ∃ z, z < r ∧ N (W b) z = N (W b) r ∧ N W₀ r + 1 ≤ N W₀ z := by
      set T := ((W b).roots.toFinset ∪ W₀.roots.toFinset).filter (· < r) with hT
      obtain ⟨m, hm⟩ := (insert (r - 1) T).exists_maximal (insert_nonempty _ _)
      have hmr : m < r := by
        rcases mem_insert.1 hm.1 with h | h
        · rw [h]; linarith
        · exact (mem_filter.1 h).2
      obtain ⟨z, hmz, hzr⟩ := exists_between hmr
      have nobetween : ∀ t ∈ (W b).roots.toFinset ∪ W₀.roots.toFinset, t < r → t < z := by
        intro t ht htr
        have htT : t ∈ insert (r - 1) T := mem_insert_of_mem (mem_filter.2 ⟨ht, htr⟩)
        rcases le_or_gt t m with h | h
        · exact h.trans_lt hmz
        · exact absurd (hm.2 htT h.le) (not_le.2 h)
      refine ⟨z, hzr, ?_, ?_⟩
      · refine Multiset.countP_congr rfl fun t ht => propext ⟨fun h => ?_, fun h => hzr.trans h⟩
        rcases lt_trichotomy t r with h' | h' | h'
        · exact absurd (nobetween t (mem_union_left _ (Multiset.mem_toFinset.2 ht)) h')
            (not_lt.2 h.le)
        · exact absurd (h' ▸ (mem_roots'.1 ht).2) he
        · exact h'
      · have : r ::ₘ W₀.roots.filter (r < ·) ≤ W₀.roots.filter (z < ·) := by
          refine (Multiset.le_iff_subset ?_).2 fun t ht => ?_
          · rw [Multiset.nodup_cons]
            exact ⟨fun hc => lt_irrefl _ (Multiset.mem_filter.1 hc).2, g₀.nodup.filter _⟩
          rcases Multiset.mem_cons.1 ht with rfl | ht
          · exact Multiset.mem_filter.2 ⟨hr0, hzr⟩
          · obtain ⟨h1, h2⟩ := Multiset.mem_filter.1 ht
            exact Multiset.mem_filter.2 ⟨h1, hzr.trans h2⟩
        have := Multiset.card_le_card this
        rw [Multiset.card_cons] at this
        rw [N, N, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
        exact this
    have := (hN z (hzr.trans rneg)).2
    omega
  have := sign_eval g.splits g.lc_pos he
  rw [hkey] at this
  exact this.le

/-- **box lemma** (Theorem 3.3), for an indexed family of real multisets -/
theorem box_family {ι : Type*} (L n : ℕ) (hL : 1 ≤ L) (b₀ : Multiset ℝ) (B : Finset ι)
    (β : ι → Multiset ℝ) (c : ι → ℝ) (hc : ∀ b ∈ B, 0 ≤ c b) (h₀ : Adm L n b₀)
    (hB : ∀ b ∈ B, Adm L n (β b))
    (hlow : ∀ b ∈ B, Dom b₀ (β b)) (hup : ∀ b ∈ B, Dom (β b) (b₀.map (· + 1)))
    (W : ι → ℝ[X]) (hW : ∀ b ∈ B, IsW (β b) (W b)) : (∑ b ∈ B, C (c b) * W b).Splits  := by
  obtain ⟨W₀, -, g₀, -, hdeg, halt⟩ := box_data L n hL b₀ B β c hc h₀ hB hlow hup W hW
  set S := W₀.roots.toFinset with hS
  have hSv : S.val = W₀.roots := by rw [hS, Multiset.toFinset_val, g₀.nodup.dedup]
  have hScard : S.card = W₀.natDegree := by rw [← g₀.card, ← hSv]; rfl
  refine splits_of_alternating S _ (hScard ▸ hdeg) fun r hr => ?_
  have hr0 : r ∈ W₀.roots := Multiset.mem_toFinset.1 hr
  have hMr : (S.filter (r < ·)).card = N W₀ r := by
    rw [N, Multiset.countP_eq_card_filter, ← hSv, ← filter_val]
    rfl
  rw [hMr]
  exact halt r hr0

end BoxProof

/-! ## The box lemma as stated in the target file -/

namespace NaturalDescents

/-- values `∏ (m + b)` for a multiset of real numbers -/
def fval (b : Multiset ℝ) (m : ℕ) : ℝ := (b.map fun a => (m : ℝ) + a).prod

/-- **Theorem 3.3** (box lemma), for real multisets. Domination of sorted multisets is
`List.Forall₂`. -/
theorem box (L n : ℕ) (hL : 1 ≤ L) (b₀ : Multiset ℝ) (B : Finset (Multiset ℝ))
    (c : Multiset ℝ → ℝ) (hc : ∀ b ∈ B, 0 ≤ c b)
    (hB : ∀ b ∈ insert b₀ B, b.card = n ∧ (∀ a ∈ b, 1 ≤ a ∧ a ≤ L + 1) ∧
      ∀ a : ℕ, 1 ≤ a → a ≤ L → (a : ℝ) ∈ b)
    (hbox : ∀ b ∈ B, List.Forall₂ (fun x y => x ≤ y ∧ y ≤ x + 1)
      (b₀.sort (· ≤ ·)) (b.sort (· ≤ ·)))
    (W : Multiset ℝ → ℝ[X])
    (hW : ∀ b ∈ B, (W b : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ (n + 1) * PowerSeries.mk (fval b)) :
    (∑ b ∈ B, C (c b) * W b).Splits := by
  refine BoxProof.box_family L n hL b₀ B id c hc (hB b₀ (mem_insert_self _ _))
    (fun b hb => hB b (mem_insert_of_mem hb)) (fun b hb => ?_) (fun b hb => ?_) W (fun b hb => ?_)
  · exact BoxProof.dom_of_sorted ((hbox b hb).imp fun _ _ h => h.1)
  · have h : List.Forall₂ (fun x y => x ≤ y) (b.sort (· ≤ ·))
        ((b₀.sort (· ≤ ·)).map (· + 1)) :=
      List.forall₂_map_right_iff.2 ((hbox b hb).flip.imp fun _ _ h => h.2)
    have e : (((b₀.sort (· ≤ ·)).map (· + 1) : List ℝ) : Multiset ℝ) = b₀.map (· + 1) := by
      rw [← Multiset.map_coe, Multiset.sort_eq]
    refine ⟨?_, fun y => ?_⟩
    · have := h.length_eq
      rw [Multiset.length_sort, List.length_map, Multiset.length_sort] at this
      rwa [Multiset.card_map]
    · have := BoxProof.countP_le_of_forall₂ h y
      rwa [← Multiset.coe_countP, ← Multiset.coe_countP, Multiset.sort_eq, e] at this
  · have hn := (hB b (mem_insert_of_mem hb)).1
    have := hW b hb
    rw [← hn] at this
    exact this

end NaturalDescents

#print axioms BoxProof.step_good
#print axioms BoxProof.step_mono
#print axioms BoxProof.raise_interlace
#print axioms BoxProof.box_family
#print axioms NaturalDescents.box
