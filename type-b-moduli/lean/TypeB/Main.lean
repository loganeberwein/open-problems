import TypeB.Axis

/-!
# Steps 5-7 and the theorem (Conjecture 4.13 of Ferroni-Pagaria-Vecchi)
-/

namespace TypeB

open Polynomial Finset Set Filter Topology Complex
open scoped Real

/-! ## Step 5: at most `n - 1` zeros in the right half-plane -/

/-- argument of `iη - z`, continuous in `η` -/
noncomputable def th (z : ℂ) (η : ℝ) : ℝ :=
  (if 0 < z.re then π else 0) + Real.arctan ((η - z.im) / (-z.re))

theorem continuous_th (z : ℂ) : Continuous (th z) := by
  unfold th
  exact continuous_const.add (Real.continuous_arctan.comp
    ((continuous_id.sub continuous_const).div_const _))

theorem polar (z : ℂ) (hz : z.re ≠ 0) (η : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ I * η - z = ρ * exp (th z η * I) := by
  set t := (η - z.im) / (-z.re) with ht
  have hq : 0 < Real.sqrt (1 + t ^ 2) := by positivity
  refine ⟨|z.re| * Real.sqrt (1 + t ^ 2), mul_pos (abs_pos.2 hz) hq, ?_⟩
  have e1 : exp ((Real.arctan t : ℂ) * I) * (Real.sqrt (1 + t ^ 2) : ℂ) = 1 + t * I := by
    rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_arctan, Real.sin_arctan]
    have : (Real.sqrt (1 + t ^ 2) : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
    push_cast
    field_simp
  have e2 : (-z.re : ℝ) * (1 + (t:ℂ) * I) = I * η - z := by
    have : (-z.re) * t = η - z.im := by rw [ht]; field_simp
    apply Complex.ext
    · simp
    · simp only [mul_im, ofReal_re, add_im, one_im, I_re, I_im, mul_zero, ofReal_im, mul_one,
        add_zero, zero_add, zero_mul, sub_im, mul_re, sub_zero]
      linarith
  have e3 : ((|z.re| : ℝ) : ℂ) * exp (((if 0 < z.re then π else 0 : ℝ)) * I) = ((-z.re : ℝ) : ℂ) := by
    split_ifs with h
    · rw [abs_of_pos h, exp_pi_mul_I]; push_cast; ring
    · have h' : z.re < 0 := lt_of_le_of_ne (not_lt.1 h) hz
      rw [abs_of_neg h']; simp
  rw [← e2, ← e3, ← e1]
  unfold th
  rw [← ht, ofReal_add, add_mul, exp_add]
  push_cast
  ring

theorem tendsto_th (z : ℂ) (hz : z.re ≠ 0) : Tendsto (th z) atTop (𝓝 (π / 2)) := by
  have h1 : Tendsto (fun η : ℝ => η - z.im) atTop atTop :=
    tendsto_atTop_add_const_right _ (-z.im) tendsto_id
  rcases lt_or_gt_of_ne hz with h | h
  · have h2 : Tendsto (fun η : ℝ => (η - z.im) / (-z.re)) atTop atTop :=
      h1.atTop_div_const (neg_pos.2 h)
    have := (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp h2
    have := this.const_add (0:ℝ)
    rw [zero_add] at this
    refine this.congr fun η => ?_
    simp [th, not_lt.2 h.le]
  · have h2 : Tendsto (fun η : ℝ => (η - z.im) / (-z.re)) atTop atBot :=
      h1.atTop_div_const_of_neg (neg_lt_zero.2 h)
    have := (Real.tendsto_arctan_atBot.mono_right nhdsWithin_le_nhds).comp h2
    have := this.const_add π
    rw [show π + -(π / 2) = π / 2 by ring] at this
    refine this.congr fun η => ?_
    simp [th, h]

theorem continuous_sum_th (M : Multiset ℂ) : Continuous fun η => (M.map fun z => th z η).sum :=
  continuous_multiset_sum M fun z _ => continuous_th z

theorem tendsto_sum_th (M : Multiset ℂ) (h : ∀ z ∈ M, z.re ≠ 0) :
    Tendsto (fun η => (M.map fun z => th z η).sum) atTop (𝓝 (Multiset.card M * (π / 2))) := by
  have := tendsto_multiset_sum (f := fun z η => th z η) (x := atTop) (a := fun _ => π / 2) M
    fun z hz => tendsto_th z (h z hz)
  simpa [Multiset.map_const', nsmul_eq_mul] using this

theorem polar_prod (M : Multiset ℂ) (h : ∀ z ∈ M, z.re ≠ 0) (η : ℝ) :
    ∃ ρ : ℝ, 0 < ρ ∧ (M.map fun z => I * η - z).prod
      = ρ * exp (((M.map fun z => th z η).sum : ℝ) * I) := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | cons z M ih =>
    obtain ⟨ρ, hρ, e⟩ := ih fun w hw => h w (Multiset.mem_cons_of_mem hw)
    obtain ⟨r, hr, e'⟩ := polar z (h z (Multiset.mem_cons_self _ _)) η
    refine ⟨r * ρ, mul_pos hr hρ, ?_⟩
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons, e, e',
      ofReal_add, add_mul, exp_add]
    push_cast
    ring

theorem sum_th_zero (M : Multiset ℂ) (hM : M.map (starRingEnd ℂ) = M) :
    (M.map fun z => th z 0).sum = (M.filter fun z => 0 < z.re).card * π := by
  have split : ∀ M : Multiset ℂ, (M.map fun z => th z 0).sum
      = (M.filter fun z => 0 < z.re).card * π
        + (M.map fun z => Real.arctan (z.im / z.re)).sum := by
    intro M
    induction M using Multiset.induction_on with
    | empty => simp
    | cons z M ih =>
      have e : (0 - z.im) / (-z.re) = z.im / z.re := by rw [zero_sub, neg_div_neg_eq]
      rw [Multiset.map_cons, Multiset.sum_cons, ih, Multiset.map_cons, Multiset.sum_cons, th, e]
      by_cases h : 0 < z.re
      · rw [Multiset.filter_cons_of_pos (p := fun z : ℂ => 0 < z.re) _ h, if_pos h,
          Multiset.card_cons]
        push_cast; ring
      · rw [Multiset.filter_cons_of_neg (p := fun z : ℂ => 0 < z.re) _ h, if_neg h]
        ring
  have h0 : (M.map fun z => Real.arctan (z.im / z.re)).sum = 0 := by
    have h1 : (M.map fun z => Real.arctan (z.im / z.re)).sum
        = -(M.map fun z => Real.arctan (z.im / z.re)).sum := by
      conv_lhs => rw [← hM]
      rw [Multiset.map_map, ← Multiset.sum_map_neg]
      congr 1
      refine Multiset.map_congr rfl fun z _ => ?_
      simp [neg_div, Real.arctan_neg]
    linarith
  rw [split, h0, add_zero]

variable {s : ℝ} (hs : 0 < s)
include hs

theorem NC_eval_I_ne {n : ℕ} (hn : 1 ≤ n) (η : ℝ) : (NC s n).eval (I * η) ≠ 0 := by
  have pos : ∀ η : ℝ, 0 < η → (NC s n).eval (I * η) ≠ 0 := by
    intro η h0 h
    have := Q_pos hs hn h0
    unfold Q at this
    rw [h] at this
    simp at this
  rcases lt_trichotomy η 0 with h | h | h
  · intro e
    refine pos (-η) (by linarith) ?_
    have c : (NC s n).map (starRingEnd ℂ) = NC s n := by
      unfold NC
      rw [Polynomial.map_map]
      congr 1
    have : (NC s n).eval (starRingEnd ℂ (I * η)) = starRingEnd ℂ ((NC s n).eval (I * η)) := by
      conv_lhs => rw [← c]
      rw [eval_map_apply]
    rw [e, map_zero] at this
    rw [show I * ((-η : ℝ) : ℂ) = starRingEnd ℂ (I * η) by simp]
    exact this
  · subst h
    rw [ofReal_zero, mul_zero]
    have e : (NC s n).eval 0 = (((N s n).eval 0 : ℝ) : ℂ) := by
      unfold NC
      have := eval_map_apply (p := N s n) (algebraMap ℝ ℂ) (0:ℝ)
      simpa using this
    rw [e, ofReal_ne_zero]
    intro h
    have := N_eval_zero hs n hn
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  · exact pos η h

/-- the number of zeros of `N_n` in the right half-plane is at most `n - 1` -/
theorem right_half {n : ℕ} (hn : 1 ≤ n) :
    ((NC s n).roots.filter fun z => 0 < z.re).card ≤ n - 1 := by
  set Z := (NC s n).roots with hZ
  have hdeg : (NC s n).natDegree = 3 * n - 3 := by
    unfold NC
    rw [natDegree_map, (N_degree hs n hn).1]
  have hcard : Multiset.card Z = (NC s n).natDegree := IsAlgClosed.card_roots_eq_natDegree
  have hlc : (NC s n).leadingCoeff = (((N s n).leadingCoeff : ℝ) : ℂ) := by
    unfold NC; rw [leadingCoeff_map]; rfl
  have hlcpos := (N_degree hs n hn).2
  have hne0 : NC s n ≠ 0 := by
    rw [Ne, ← leadingCoeff_eq_zero, hlc, ofReal_eq_zero]
    exact hlcpos.ne'
  have hre : ∀ z ∈ Z, z.re ≠ 0 := by
    intro z hz h
    have h1 : z = I * z.im := by apply Complex.ext <;> simp [h]
    have h2 := (mem_roots hne0).1 hz
    rw [IsRoot, h1] at h2
    exact NC_eval_I_ne hs hn _ h2
  have hconj : Z.map (starRingEnd ℂ) = Z := by
    have c : (NC s n).map (starRingEnd ℂ) = NC s n := by
      unfold NC
      rw [Polynomial.map_map]
      congr 1
    rw [hZ, roots_map_of_injective_of_card_eq_natDegree (starRingEnd ℂ).injective hcard, c]
  set Φ : ℝ → ℝ := fun η => (Z.map fun z => th z η).sum - (n + 1) * Real.arctan (η / s)
    + π / 2 + (n - 1) * π with hΦ
  have hcont : Continuous Φ :=
    (((continuous_sum_th Z).sub (continuous_const.mul
      (Real.continuous_arctan.comp (continuous_id.div_const s)))).add continuous_const).add
      continuous_const
  have hcos : ∀ η, 0 < η → 0 < Real.cos (Φ η) := by
    intro η h0
    obtain ⟨ρ, hρ, e⟩ := polar_prod Z hre η
    have hs' : (-(s:ℂ)).re ≠ 0 := by simpa using hs.ne'
    obtain ⟨r, hr, e'⟩ := polar (-(s:ℂ)) hs' η
    have eth : th (-(s:ℂ)) η = Real.arctan (η / s) := by
      unfold th
      have : ¬ (0:ℝ) < -s := by linarith
      simp [this]
    rw [eth, sub_neg_eq_add] at e'
    have ev : (NC s n).eval (I * η)
        = (((N s n).leadingCoeff : ℝ) : ℂ) * (Z.map fun z => I * η - z).prod := by
      conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C hcard]
      rw [eval_mul, eval_C, eval_multiset_prod, Multiset.map_map, hlc]
      congr 2
      refine Multiset.map_congr rfl fun z _ => ?_
      simp
    set c := (N s n).leadingCoeff with hc
    set R : ℝ := η * c * ρ / r ^ (n + 1) with hR
    have hRpos : 0 < R := by positivity
    have key : (-1 : ℂ) ^ (n - 1) * Q s n η = (R:ℂ) * exp ((Φ η : ℂ) * I) := by
      have e1 : (-1 : ℂ) ^ (n - 1) = exp ((((n:ℝ) - 1) * π : ℝ) * I) := by
        rw [← exp_pi_mul_I, ← exp_nat_mul]
        congr 1
        rw [Nat.cast_sub hn]; push_cast; ring
      have e2 : (I : ℂ) = exp (((π / 2 : ℝ) : ℂ) * I) := by
        rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
        simp
      have e3 : exp ((Φ η : ℂ) * I)
          = exp ((((n:ℝ) - 1) * π : ℝ) * I) * exp (((π / 2 : ℝ) : ℂ) * I)
            * exp ((((Z.map fun z => th z η).sum : ℝ) : ℂ) * I)
            / exp ((Real.arctan (η / s) : ℂ) * I) ^ (n + 1) := by
        rw [← exp_nat_mul, ← exp_add, ← exp_add, ← exp_sub, hΦ]
        congr 1
        push_cast; ring
      rw [e3, ← e1, ← e2]
      unfold Q
      rw [ev, e, e', hR]
      have hr' : (r:ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      have hE := exp_ne_zero ((Real.arctan (η / s) : ℂ) * I)
      rw [mul_pow]
      push_cast
      field_simp
    have h1 := Q_pos hs hn h0
    have h2 : ((-1 : ℂ) ^ (n - 1) * Q s n η).re = (-1) ^ (n - 1) * (Q s n η).re := by
      rw [show (-1 : ℂ) ^ (n - 1) = (((-1 : ℝ) ^ (n - 1) : ℝ) : ℂ) by push_cast; rfl,
        re_ofReal_mul]
    rw [← h2, key, re_ofReal_mul, exp_ofReal_mul_I_re] at h1
    exact pos_of_mul_pos_right h1 hRpos.le
  -- `Φ` stays in one period
  set a : ℝ := 2 * π * (n - 1) - π / 2 with ha
  have hlim : Tendsto Φ atTop (𝓝 a) := by
    have h1 := tendsto_sum_th Z hre
    have h2 : Tendsto (fun η : ℝ => Real.arctan (η / s)) atTop (𝓝 (π / 2)) :=
      (Real.tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
        (tendsto_id.atTop_div_const hs)
    have := ((h1.sub (h2.const_mul ((n:ℝ) + 1))).add_const (π / 2)).add_const (((n:ℝ) - 1) * π)
    have e : (Multiset.card Z : ℝ) * (π / 2) - ((n:ℝ) + 1) * (π / 2) + π / 2 + ((n:ℝ) - 1) * π
        = a := by
      rw [hcard, hdeg, Nat.cast_sub (by omega : 3 ≤ 3 * n), ha]
      push_cast; ring
    rw [e] at this
    exact this
  have hpi := Real.pi_pos
  have c0 : ∀ k : ℕ, Real.cos (a + k * π) = 0 → True := fun _ _ => trivial
  have cosa : Real.cos a = 0 := by
    rw [ha, show 2 * π * ((n:ℝ) - 1) - π / 2 = -(π / 2) + ((n - 1 : ℕ) : ℝ) * (2 * π) by
      rw [Nat.cast_sub hn]; push_cast; ring, Real.cos_add_nat_mul_two_pi, Real.cos_neg,
      Real.cos_pi_div_two]
  have cosb : Real.cos (a + π) = 0 := by rw [Real.cos_add_pi, cosa, neg_zero]
  have large : ∀ x : ℝ, ∃ y, x < y ∧ 0 < y ∧ a < Φ y ∧ Φ y < a + π := by
    intro x
    have h1 : ∀ᶠ y in atTop, Φ y ∈ Ioo (a - π / 2) (a + π / 2) :=
      hlim.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    obtain ⟨y, ⟨hy, hxy⟩, hy0⟩ :=
      ((h1.and (eventually_gt_atTop x)).and (eventually_gt_atTop 0)).exists
    have hc := hcos y hy0
    refine ⟨y, hxy, hy0, ?_, by linarith [hy.2]⟩
    by_contra hle
    rw [not_lt] at hle
    have : Real.cos (Φ y) ≤ 0 := by
      have e' : Real.cos (Φ y) = -Real.sin (a - Φ y) := by
        have h := Real.cos_add a (Φ y - a)
        rw [show a + (Φ y - a) = Φ y by ring, cosa, zero_mul, zero_sub] at h
        have hsa : Real.sin a = -1 := by
          rw [ha, show 2 * π * ((n:ℝ) - 1) - π / 2 = -(π / 2) + ((n - 1 : ℕ) : ℝ) * (2 * π) by
            rw [Nat.cast_sub hn]; push_cast; ring, Real.sin_add_nat_mul_two_pi, Real.sin_neg,
            Real.sin_pi_div_two]
        rw [h, hsa, show a - Φ y = -(Φ y - a) by ring, Real.sin_neg]
        ring
      rw [e']
      have := Real.sin_nonneg_of_nonneg_of_le_pi (x := a - Φ y) (by linarith)
        (by linarith [hy.1])
      linarith
    linarith
  have upper : ∀ η, 0 < η → Φ η < a + π := by
    intro η h0
    by_contra hge
    rw [not_lt] at hge
    obtain ⟨y, hy1, -, -, hy4⟩ := large η
    obtain ⟨z, hz, hzv⟩ := intermediate_value_Icc' hy1.le hcont.continuousOn ⟨hy4.le, hge⟩
    have := hcos z (h0.trans_le hz.1)
    rw [hzv, cosb] at this
    exact lt_irrefl _ this
  have h0le : Φ 0 ≤ a + π := by
    have : Tendsto Φ (𝓝[>] 0) (𝓝 (Φ 0)) := (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto this ?_
    filter_upwards [self_mem_nhdsWithin] with η hη using (upper η hη).le
  have e0 : Φ 0 = ((Z.filter fun z => 0 < z.re).card : ℝ) * π + π / 2 + ((n:ℝ) - 1) * π := by
    simp only [hΦ, sum_th_zero Z hconj, zero_div, Real.arctan_zero, mul_zero, sub_zero]
  rw [e0, ha] at h0le
  have : ((Z.filter fun z => 0 < z.re).card : ℝ) ≤ (n:ℝ) - 1 := by
    have h : (((Z.filter fun z => 0 < z.re).card : ℝ) - ((n:ℝ) - 1)) * π ≤ 0 := by linarith
    have := nonpos_of_mul_nonpos_left h hpi
    linarith
  have h2 : ((Z.filter fun z => 0 < z.re).card : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub hn]; simpa using this
  exact_mod_cast h2

/-- the positive zeros of `N_n`: exactly `n - 1`, all simple -/
theorem positive_zeros {n : ℕ} (hn : 1 ≤ n) : ∃ Z : Finset ℝ, Z.card = n - 1 ∧
    (N s n).roots.filter (fun x => 0 < x) = Z.val := by
  obtain ⟨Z, hc, hZ⟩ := at_least_zeros hs n hn
  refine ⟨Z, hc, (Multiset.eq_of_le_of_card_le ?_ ?_).symm⟩
  · refine (Multiset.le_iff_subset Z.nodup).2 fun x hx => ?_
    rw [Multiset.mem_filter, mem_roots (N_ne_zero hs hn)]
    exact ⟨(hZ x hx).2, (hZ x hx).1⟩
  · have hne : (N s n).map (algebraMap ℝ ℂ) ≠ 0 :=
      (Polynomial.map_ne_zero_iff (algebraMap ℝ ℂ).injective).2 (N_ne_zero hs hn)
    have h1 := map_roots_le (f := algebraMap ℝ ℂ) hne
    have h2 := Multiset.filter_le_filter (fun z : ℂ => 0 < z.re) h1
    rw [Multiset.filter_map] at h2
    have h3 := (Multiset.card_le_card h2).trans (right_half hs hn)
    rw [Multiset.card_map] at h3
    rw [Finset.card_val, hc]
    exact h3

/-! ## Step 6 -/

theorem F_one {n : ℕ} : F s n 1 = H s n 1 := by
  unfold F
  have : g s 1 = 1 := by
    unfold g
    rw [u_one]
    have : 1 + s ≠ 0 := by linarith
    simp [this]
  rw [this, one_pow, div_one]

theorem B_eval_F (n : ℕ) : (B n).eval (-s) = 2 ^ n * (1 + s) * F s n 1 := by
  rw [B_eval hs, F_one hs]

theorem B_zero_iff (n : ℕ) : (B n).eval (-s) = 0 ↔ F s n 1 = 0 := by
  have : (2:ℝ) ^ n * (1 + s) ≠ 0 := mul_ne_zero (pow_ne_zero _ two_ne_zero) (by linarith)
  rw [B_eval_F hs, mul_eq_zero, or_iff_right this]

/-- the positive zeros of `F_n` -/
theorem F_zeros {n : ℕ} (hn : 1 ≤ n) : ∃ Z : Finset ℝ, Z.card = n - 1 ∧
    ∀ x, x ∈ Z ↔ 0 < x ∧ F s n x = 0 := by
  obtain ⟨Z, hc, h⟩ := positive_zeros hs hn
  refine ⟨Z, hc, fun x => ?_⟩
  have : x ∈ Z ↔ x ∈ (N s n).roots.filter (fun x => 0 < x) := by rw [h]; rfl
  rw [this, Multiset.mem_filter, mem_roots (N_ne_zero hs hn), and_comm]
  exact and_congr_right fun hx => (F_eq_zero_iff hs hn hx).symm

/-- simple zeros: the derivative does not vanish -/
theorem F_simple {n : ℕ} (hn : 1 ≤ n) (h1 : F s n 1 = 0) : F s (n + 1) 1 ≠ 0 := by
  have hN : (N s n).eval 1 = 0 := (F_eq_zero_iff hs hn one_pos).1 h1
  have hN' : (derivative (N s n)).eval 1 ≠ 0 := by
    intro h
    have h2 : 1 < (N s n).rootMultiplicity 1 :=
      (one_lt_rootMultiplicity_iff_isRoot (N_ne_zero hs hn)).2 ⟨hN, h⟩
    obtain ⟨Z, _, hZ⟩ := positive_zeros hs hn
    have h3 : ((N s n).roots.filter fun x => 0 < x).count 1 ≤ 1 := by
      rw [hZ]; exact Multiset.nodup_iff_count_le_one.1 Z.nodup 1
    rw [Multiset.count_filter_of_pos (p := fun x : ℝ => 0 < x) one_pos, count_roots] at h3
    omega
  set R : ℝ → ℝ := fun w => w / ((w + s) ^ (n + 1) * (w ^ 2 + s) ^ (n - 1)) / g s w ^ n with hR
  have e : F s n = fun w => R w * (N s n).eval w := by
    funext w
    unfold F H
    rw [if_neg (by omega), hR]
    ring
  have h1s : (1:ℝ) + s ≠ 0 := by linarith
  have h1s' : (1:ℝ) ^ 2 + s ≠ 0 := by rw [one_pow]; exact h1s
  have g1 : g s 1 = 1 := by
    unfold g; rw [u_one]; simp [h1s]
  have dR : DifferentiableAt ℝ R 1 := by
    have dg : DifferentiableAt ℝ (g s) 1 := by
      unfold g u
      exact ((differentiableAt_id.rpow_const (Or.inl one_ne_zero)).mul
        ((differentiableAt_id.pow 2).add_const s)).div_const _
    refine (differentiableAt_id.div ?_ ?_).div (dg.pow n) ?_
    · exact (((differentiableAt_id (𝕜 := ℝ)).add_const s).pow (n + 1)).mul
        ((((differentiableAt_id (𝕜 := ℝ)).pow 2).add_const s).pow (n - 1))
    · exact mul_ne_zero (pow_ne_zero (n + 1) h1s) (pow_ne_zero (n - 1) h1s')
    · show g s 1 ^ n ≠ 0
      rw [g1, one_pow]; exact one_ne_zero
  have d1 := F_tower hs n 1 one_pos
  have d2 : HasDerivAt (F s n) (deriv R 1 * (N s n).eval 1 + R 1 * (derivative (N s n)).eval 1)
      1 := by
    rw [e]; exact dR.hasDerivAt.mul ((N s n).hasDerivAt 1)
  have h := d1.unique d2
  rw [hN, mul_zero, zero_add] at h
  intro h0
  rw [h0, mul_zero] at h
  refine mul_ne_zero ?_ hN' h.symm
  rw [hR]
  simp only [g1, one_pow, div_one]
  exact div_ne_zero one_ne_zero (mul_ne_zero (pow_ne_zero _ h1s) (pow_ne_zero _ (by
    rw [← one_pow 2]; exact h1s')))

/-- **Step 6**, in terms of `F` -/
theorem F_alternate {m : ℕ} (hm : 1 ≤ m) (h1 : F s (m + 1) 1 = 0) :
    F s m 1 * F s (m + 2) 1 < 0 := by
  obtain ⟨Z, hZc, hZ⟩ := F_zeros hs hm
  obtain ⟨Z', hZ'c, hZ'⟩ := F_zeros hs (show 1 ≤ m + 1 by omega)
  -- every gap of `Z` contains a zero of `F_{m+1}`
  have gap : ∀ a ∈ insert (0:ℝ) Z, ∃ y ∈ Z', a < y ∧ ∀ z ∈ Z, a < z → y < z := by
    intro a ha
    have ha0 : 0 ≤ a := by
      rcases Finset.mem_insert.1 ha with rfl | h
      · exact le_rfl
      · exact ((hZ a).1 h).1.le
    have hta : Tendsto (F s m) (𝓝[>] a) (𝓝 0) := by
      rcases Finset.mem_insert.1 ha with rfl | h
      · exact F_tendsto_zero hs hm
      · have := (F_tower hs m a ((hZ a).1 h).1).continuousAt.tendsto
        rw [((hZ a).1 h).2] at this
        exact this.mono_left nhdsWithin_le_nhds
    have zero : ∀ x, 0 < x → cc s x * F s (m + 1) x = 0 → x ∈ Z' := fun x hx h =>
      (hZ' x).2 ⟨hx, (mul_eq_zero.1 h).resolve_left (cc_neg hs hx).ne⟩
    by_cases hb : (Z.filter fun z => a < z).Nonempty
    · set b := (Z.filter fun z => a < z).min' hb with hbdef
      have hbm := Finset.mem_filter.1 ((Z.filter fun z => a < z).min'_mem hb)
      rw [← hbdef] at hbm
      obtain ⟨x, hx, hx'⟩ := rolle_left (f := F s m) (f' := fun w => cc s w * F s (m + 1) w)
        hbm.2 hta (fun t ht => F_tower hs m t (ha0.trans_lt ht)) ((hZ b).1 hbm.1).2
        (F_ne_somewhere hs hm a b ha0 hbm.2)
      refine ⟨x, zero x (ha0.trans_lt hx.1) hx', hx.1, fun z hz haz => hx.2.trans_le ?_⟩
      exact Finset.min'_le _ _ (Finset.mem_filter.2 ⟨hz, haz⟩)
    · obtain ⟨c, hc, hfc⟩ := F_ne_somewhere hs hm a (a + 1) ha0 (by linarith)
      have hε : 0 < |F s m c| / 2 := by have := abs_pos.2 hfc; linarith
      obtain ⟨p, hp, hfp⟩ := small_right_of_tendsto hta hc.1 hε
      obtain ⟨q, hq, hfq⟩ := small_atTop_of_tendsto (c := c) (F_tendsto_atTop hs hm) hε
      obtain ⟨x, hx, hx'⟩ := rolle_of_small (f' := fun w => cc s w * F s (m + 1) w) hp.2 hq
        (fun t ht => F_tower hs m t ((ha0.trans_lt hp.1).trans_le ht.1)) hfc hfp hfq
      have hax : a < x := hp.1.trans hx.1
      refine ⟨x, zero x (ha0.trans_lt hax) hx', hax, fun z hz haz => ?_⟩
      exact absurd ⟨z, Finset.mem_filter.2 ⟨hz, haz⟩⟩ hb
  choose! f hfZ' hfa hfb using gap
  have inj : InjOn f (insert (0:ℝ) Z : Finset ℝ) := by
    have key : ∀ a ∈ insert (0:ℝ) Z, ∀ b ∈ insert (0:ℝ) Z, a < b → f a ≠ f b := by
      intro a ha b hb hab h
      have hbZ : b ∈ Z := by
        rcases Finset.mem_insert.1 hb with rfl | h'
        · rcases Finset.mem_insert.1 ha with rfl | h''
          · exact absurd hab (lt_irrefl _)
          · exact absurd ((hZ a).1 h'').1 (not_lt.2 hab.le)
        · exact h'
      have h1 := hfb a ha b hbZ hab
      have h2 := hfa b hb
      rw [h] at h1
      exact lt_irrefl _ (h1.trans h2)
    intro a ha b hb h
    rcases lt_trichotomy a b with hab | hab | hab
    · exact absurd h (key a ha b hb hab)
    · exact hab
    · exact absurd h.symm (key b hb a ha hab)
  have h0Z : (0:ℝ) ∉ Z := fun h => lt_irrefl _ ((hZ 0).1 h).1
  have img : (insert (0:ℝ) Z).image f = Z' := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hfZ') ?_
    rw [Finset.card_image_of_injOn inj, Finset.card_insert_of_notMem h0Z, hZc, hZ'c]
    omega
  have h1Z' : (1:ℝ) ∈ Z' := (hZ' 1).2 ⟨one_pos, h1⟩
  -- the left end of the gap containing `1`
  have hne : ((insert (0:ℝ) Z).filter fun a => a < 1).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_insert_self _ _, one_pos⟩⟩
  set l := ((insert (0:ℝ) Z).filter fun a => a < 1).max' hne with hl
  have hlm := Finset.mem_filter.1 (((insert (0:ℝ) Z).filter fun a => a < 1).max'_mem hne)
  rw [← hl] at hlm
  have hl0 : 0 ≤ l := by
    rcases Finset.mem_insert.1 hlm.1 with h | h
    · rw [h]
    · exact ((hZ l).1 h).1.le
  have only : ∀ y ∈ Z', l < y → y ≤ 1 → y = 1 := by
    have left : ∀ y ∈ Z', l < y → y ≤ 1 → y = f l := by
      intro y hy hly hy1
      rw [← img] at hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hy
      have ha1 : a < 1 := (hfa a ha).trans_le hy1
      have hal : a ≤ l := Finset.le_max' _ _ (Finset.mem_filter.2 ⟨ha, ha1⟩)
      rcases hal.lt_or_eq with h | h
      · have hlZ : l ∈ Z := by
          rcases Finset.mem_insert.1 hlm.1 with h' | h'
          · rcases Finset.mem_insert.1 ha with rfl | h''
            · exact absurd (h.trans_eq h') (lt_irrefl _)
            · exact absurd ((hZ a).1 h'').1 (not_lt.2 (h.trans_eq h').le)
          · exact h'
        exact absurd (hly.trans (hfb a ha l hlZ h)) (lt_irrefl _)
      · rw [h]
    intro y hy hly hy1
    rw [left y hy hly hy1, ← left 1 h1Z' hlm.2 le_rfl]
  have h1Z : (1:ℝ) ∉ Z := by
    intro h
    exact F_simple hs hm ((hZ 1).1 h).2 h1
  have hFm : F s m 1 ≠ 0 := fun h => h1Z ((hZ 1).2 ⟨one_pos, h⟩)
  have htl : Tendsto (F s m) (𝓝[>] l) (𝓝 0) := by
    rcases Finset.mem_insert.1 hlm.1 with h | h
    · rw [h]; exact F_tendsto_zero hs hm
    · have := (F_tower hs m l ((hZ l).1 h).1).continuousAt.tendsto
      rw [((hZ l).1 h).2] at this
      exact this.mono_left nhdsWithin_le_nhds
  -- a point where `F_m F_{m+1}` is negative
  have hε : 0 < |F s m 1| / 2 := by have := abs_pos.2 hFm; linarith
  obtain ⟨p, hp, hfp⟩ := small_right_of_tendsto htl hlm.2 hε
  obtain ⟨c, hc, hmvt⟩ := exists_hasDerivAt_eq_slope (F s m) (fun w => cc s w * F s (m + 1) w)
    hp.2 (fun t ht => (F_tower hs m t ((hl0.trans_lt hp.1).trans_le
      ht.1)).continuousAt.continuousWithinAt)
    (fun t ht => F_tower hs m t ((hl0.trans_lt hp.1).trans ht.1))
  have hc0 : 0 < c := (hl0.trans_lt hp.1).trans hc.1
  have sgn : F s m 1 * F s (m + 1) c < 0 := by
    have h2 : 0 < F s m 1 * (cc s c * F s (m + 1) c) := by
      rw [hmvt, ← mul_div_assoc]
      refine div_pos ?_ (by linarith [hp.2])
      have h3 : |F s m 1 * F s m p| < F s m 1 * F s m 1 := by
        rw [abs_mul, ← abs_mul_abs_self (F s m 1)]
        exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.2 hFm)
      nlinarith [(abs_lt.1 h3).2]
    have h4 := cc_neg hs hc0
    by_contra hge
    rw [not_lt] at hge
    have : F s m 1 * (cc s c * F s (m + 1) c) = cc s c * (F s m 1 * F s (m + 1) c) := by ring
    rw [this] at h2
    exact absurd h2 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h4.le hge))
  -- hence on all of `(c, 1)`
  have sgn' : ∀ t, c < t → t < 1 → F s m 1 * F s (m + 1) t < 0 := by
    intro t hct ht1
    by_contra hge
    rw [not_lt] at hge
    have hcont : ContinuousOn (fun w => F s m 1 * F s (m + 1) w) (Icc c t) := fun w hw =>
      (continuousAt_const.mul (F_tower hs (m + 1) w
        (hc0.trans_le hw.1)).continuousAt).continuousWithinAt
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Icc hct.le hcont ⟨sgn.le, hge⟩
    have hy0 : F s (m + 1) y = 0 := (mul_eq_zero.1 hyv).resolve_left hFm
    have hyZ' : y ∈ Z' := (hZ' y).2 ⟨hc0.trans_le hy.1, hy0⟩
    have := only y hyZ' ((hp.1.trans hc.1).trans_le hy.1) (hy.2.trans ht1.le)
    exact absurd (hy.2.trans_lt ht1) (by rw [this]; exact lt_irrefl _)
  -- derivative at `1`
  have d := (F_tower hs (m + 1) 1 one_pos).const_mul (F s m 1)
  have hd : 0 ≤ F s m 1 * (cc s 1 * F s (m + 2) 1) := by
    have hs' := (hasDerivAt_iff_tendsto_slope.1 d).mono_left
      (nhdsWithin_mono (1:ℝ) (show Iio (1:ℝ) ⊆ {1}ᶜ from fun x hx => ne_of_lt hx))
    refine ge_of_tendsto hs' ?_
    filter_upwards [Ioo_mem_nhdsLT hc.2] with t ht
    rw [slope_def_field, h1, mul_zero, sub_zero]
    exact div_nonneg_of_nonpos (sgn' t ht.1 ht.2).le (by linarith [ht.2])
  have h2 := F_simple hs (show 1 ≤ m + 1 by omega) h1
  have h3 := cc_neg hs (w := 1) one_pos
  have h4 : F s m 1 * F s (m + 2) 1 ≠ 0 := mul_ne_zero hFm h2
  refine lt_of_le_of_ne ?_ h4
  by_contra hpos
  rw [not_le] at hpos
  have : F s m 1 * (cc s 1 * F s (m + 2) 1) = cc s 1 * (F s m 1 * F s (m + 2) 1) := by ring
  rw [this] at hd
  exact absurd hd (not_le.2 (mul_neg_of_neg_of_pos h3 hpos))

/-- **Step 6**: at a zero `-s` of `B_{m+1}` the neighbours have opposite signs -/
theorem B_alternate {m : ℕ} (hm : 1 ≤ m) (h : (B (m + 1)).eval (-s) = 0) :
    (B m).eval (-s) * (B (m + 2)).eval (-s) < 0 := by
  rw [B_zero_iff hs] at h
  have := F_alternate hs hm h
  rw [B_eval_F hs, B_eval_F hs]
  have h1 : (0:ℝ) < 2 ^ m * (1 + s) := mul_pos (pow_pos two_pos _) (by linarith)
  have h2 : (0:ℝ) < 2 ^ (m + 2) * (1 + s) := mul_pos (pow_pos two_pos _) (by linarith)
  have := mul_neg_of_pos_of_neg (mul_pos h1 h2) this
  nlinarith [this]

omit hs

/-! ## Step 7 -/

/-- sign of `∏ (x - σ_j)` when exactly the first `k` of the `σ_j` lie below `x` -/
theorem sign_prod {d k : ℕ} (hk : k ≤ d) (σ : Fin d → ℝ) (x : ℝ)
    (hlo : ∀ j : Fin d, j.val < k → σ j < x) (hhi : ∀ j : Fin d, k ≤ j.val → x < σ j) :
    0 < (-1) ^ (d - k) * (∏ j, (X - C (σ j))).eval x := by
  have card : (Finset.univ.filter fun j : Fin d => k ≤ j.val).card = d - k := by
    have : (Finset.univ.filter fun j : Fin d => k ≤ j.val).map Fin.valEmbedding
        = Finset.Ico k d := by
      ext y
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Fin.valEmbedding_apply, Finset.mem_Ico]
      constructor
      · rintro ⟨j, hj, rfl⟩; exact ⟨hj, j.isLt⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨y, h2⟩, h1, rfl⟩
    rw [← Finset.card_map Fin.valEmbedding, this, Nat.card_Ico]
  have e : ((-1 : ℝ)) ^ (d - k) = ∏ j : Fin d, (if k ≤ j.val then (-1:ℝ) else 1) := by
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one, card]
  rw [e, eval_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_pos fun j _ => ?_
  rw [eval_sub, eval_X, eval_C]
  split_ifs with h
  · have := hhi j h; linarith
  · have := hlo j (by omega); linarith

/-- a monic polynomial with `n` sign changes -/
theorem roots_of_signs {n : ℕ} (P : ℝ[X]) (hP : P.Monic) (hd : P.natDegree = n)
    (x : Fin (n + 1) → ℝ) (hx : StrictMono x)
    (hs : ∀ k : Fin (n + 1), 0 < (-1) ^ (n - k.val) * P.eval (x k)) :
    ∃ σ : Fin n → ℝ, StrictMono σ ∧ (∀ i, x i.castSucc < σ i ∧ σ i < x i.succ) ∧
      P = ∏ i, (X - C (σ i)) := by
  have root : ∀ i : Fin n, ∃ y, x i.castSucc < y ∧ y < x i.succ ∧ P.eval y = 0 := by
    intro i
    have h1 := hs i.castSucc
    have h2 := hs i.succ
    simp only [Fin.val_castSucc, Fin.val_succ] at h1 h2
    have e : n - i.val = n - (i.val + 1) + 1 := by have := i.isLt; omega
    rw [e, pow_succ] at h1
    have hlt : x i.castSucc < x i.succ := hx Fin.castSucc_lt_succ
    have hcont : ContinuousOn (fun y => (-1) ^ (n - (i.val + 1)) * P.eval y)
        (Icc (x i.castSucc) (x i.succ)) :=
      (continuous_const.mul P.continuous).continuousOn
    obtain ⟨y, hy, hyv⟩ := intermediate_value_Ioo hlt.le hcont
      (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨by linarith, h2⟩)
    exact ⟨y, hy.1, hy.2, (mul_eq_zero.1 hyv).resolve_left
      (pow_ne_zero _ (by norm_num))⟩
  choose σ h1 h2 h3 using root
  have mono : StrictMono σ := by
    intro i j hij
    have : i.succ ≤ j.castSucc := Fin.succ_le_castSucc_iff.2 hij
    exact (h2 i).trans_le ((hx.monotone this).trans (h1 j).le)
  refine ⟨σ, mono, fun i => ⟨h1 i, h2 i⟩, ?_⟩
  have hdvd : (∏ i, (X - C (σ i))) ∣ P := by
    have : ((Finset.univ.val.map σ).map fun a => X - C a).prod ∣ P := by
      rw [Multiset.prod_X_sub_C_dvd_iff_le_roots hP.ne_zero]
      refine (Multiset.le_iff_subset (Finset.univ.nodup.map mono.injective)).2 fun y hy => ?_
      obtain ⟨i, _, rfl⟩ := Multiset.mem_map.1 hy
      exact (mem_roots hP.ne_zero).2 (h3 i)
    rw [Multiset.map_map] at this
    exact this
  have hm : (∏ i, (X - C (σ i))).Monic := monic_prod_X_sub_C σ Finset.univ
  refine eq_of_monic_of_dvd_of_natDegree_le hm hP hdvd ?_
  rw [hd, natDegree_finsetProd_X_sub_C_eq_card, Finset.card_univ, Fintype.card_fin]

theorem far_left {n : ℕ} (hn : n ≠ 0) (P : ℝ[X]) (hP : P.Monic) (hd : P.natDegree = n) (b : ℝ) :
    ∃ M < b, 0 < (-1) ^ n * P.eval M := by
  set Q := C ((-1 : ℝ) ^ n) * P.comp (-X) with hQ
  have h1 : (P.comp (-X)).leadingCoeff = (-1) ^ n := by
    rw [comp_neg_X_leadingCoeff_eq, hP.leadingCoeff, hd, mul_one]
  have hQm : Q.Monic := by
    rw [Monic, hQ, leadingCoeff_mul, leadingCoeff_C, h1, ← mul_pow]
    norm_num
  have hQd : Q.natDegree = n := by
    rw [hQ, natDegree_C_mul (pow_ne_zero _ (by norm_num)), natDegree_comp, natDegree_neg,
      natDegree_X, mul_one, hd]
  have hdeg : 0 < Q.degree := by
    rw [degree_eq_natDegree hQm.ne_zero, hQd]
    exact_mod_cast Nat.pos_of_ne_zero hn
  have ht := Q.tendsto_atTop_of_leadingCoeff_nonneg hdeg (by rw [hQm.leadingCoeff]; exact zero_le_one)
  obtain ⟨y, hy, hy'⟩ := ((ht.eventually_gt_atTop 0).and (eventually_gt_atTop (-b))).exists
  refine ⟨-y, by linarith, ?_⟩
  simpa [hQ] using hy

theorem B_two : B 2 = X - C (-1) := by
  have h := B_succ 1
  rw [h]
  simp [B_one, B_zero, add_comm]

/-- the induction hypothesis -/
def Inv (n : ℕ) : Prop :=
  ∃ τ : Fin (n - 1) → ℝ, StrictMono τ ∧ (∀ i, τ i < 0) ∧ B n = ∏ i, (X - C (τ i)) ∧
    ∀ i : Fin (n - 1), 0 < (-1) ^ (n - 2 - i.val) * (B (n - 1)).eval (τ i)

theorem step_up (m : ℕ) (hm : 1 ≤ m) (τ : Fin m → ℝ) (hτ : StrictMono τ) (hneg : ∀ i, τ i < 0)
    (hB : B (m + 1) = ∏ i, (X - C (τ i)))
    (hsgn : ∀ i : Fin m, 0 < (-1) ^ (m - 1 - i.val) * (B m).eval (τ i)) :
    ∃ σ : Fin (m + 1) → ℝ, StrictMono σ ∧ (∀ i, σ i < 0) ∧ B (m + 2) = ∏ i, (X - C (σ i)) ∧
      (∀ i : Fin m, σ i.castSucc < τ i ∧ τ i < σ i.succ) := by
  have hmon := (B_monic_natDegree (m + 2)).1
  have hdeg : (B (m + 2)).natDegree = m + 1 := (B_monic_natDegree (m + 2)).2
  -- signs of `B_{m+2}` at the zeros of `B_{m+1}`
  have at_tau : ∀ i : Fin m, 0 < (-1) ^ (m - i.val) * (B (m + 2)).eval (τ i) := by
    intro i
    have hs : 0 < -τ i := neg_pos.2 (hneg i)
    have h0 : (B (m + 1)).eval (- -τ i) = 0 := by
      rw [neg_neg, hB, eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)
    have h := B_alternate hs hm h0
    rw [neg_neg] at h
    have e : m - i.val = m - 1 - i.val + 1 := by have := i.isLt; omega
    rw [e, pow_succ]
    have h1 := hsgn i
    have hsq : ((-1 : ℝ) ^ (m - 1 - i.val)) * (-1) ^ (m - 1 - i.val) = 1 := by
      rw [← mul_pow]; norm_num
    have h2 : (-1) ^ (m - 1 - i.val) * (B (m + 2)).eval (τ i) < 0 := by
      have h3 : ((-1) ^ (m - 1 - i.val) * (B m).eval (τ i))
          * ((-1) ^ (m - 1 - i.val) * (B (m + 2)).eval (τ i)) < 0 := by
        have : ((-1 : ℝ) ^ (m - 1 - i.val) * (B m).eval (τ i))
            * ((-1) ^ (m - 1 - i.val) * (B (m + 2)).eval (τ i))
            = (B m).eval (τ i) * (B (m + 2)).eval (τ i) := by
          linear_combination ((B m).eval (τ i) * (B (m + 2)).eval (τ i)) * hsq
        rw [this]; exact h
      by_contra hge
      rw [not_lt] at hge
      exact absurd h3 (not_lt.2 (mul_nonneg h1.le hge))
    linarith
  have hlow : ∃ M : ℝ, M < 0 ∧ (∀ i, M < τ i) ∧ 0 < (-1) ^ (m + 1) * (B (m + 2)).eval M := by
    have h0 : 0 < m := hm
    obtain ⟨M, hM, hv⟩ := far_left (Nat.succ_ne_zero m) _ hmon hdeg (τ ⟨0, h0⟩)
    exact ⟨M, hM.trans (hneg _), fun i => hM.trans_le (hτ.monotone (Fin.mk_le_of_le_val
      (Nat.zero_le _))), hv⟩
  obtain ⟨M, hM0, hMτ, hMv⟩ := hlow
  set x : Fin (m + 2) → ℝ := Fin.cons M (Fin.snoc τ 0) with hx
  have split : ∀ j : Fin (m + 1), (∃ k : Fin m, j = k.castSucc) ∨ j = Fin.last m := fun j =>
    Fin.lastCases (Or.inr rfl) (fun k => Or.inl ⟨k, rfl⟩) j
  have hxm : StrictMono x := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    rw [hx]
    refine Fin.cases ?_ (fun j => ?_) i
    · rw [Fin.castSucc_zero, Fin.cons_zero, Fin.cons_succ]
      rw [show (0 : Fin (m + 1)) = (⟨0, hm⟩ : Fin m).castSucc from rfl, Fin.snoc_castSucc]
      exact hMτ _
    · rw [← Fin.succ_castSucc, Fin.cons_succ, Fin.cons_succ, Fin.snoc_castSucc]
      rcases split j.succ with ⟨k, hk⟩ | hk
      · rw [hk, Fin.snoc_castSucc]
        refine hτ ?_
        have := congrArg Fin.val hk
        simp at this
        exact Fin.lt_def.2 (by omega)
      · rw [hk, Fin.snoc_last]
        exact hneg j
  have hxs : ∀ k : Fin (m + 2), 0 < (-1) ^ (m + 1 - k.val) * (B (m + 2)).eval (x k) := by
    intro k
    rw [hx]
    refine Fin.cases ?_ (fun j => ?_) k
    · rw [Fin.cons_zero]; simpa using hMv
    · rw [Fin.cons_succ, Fin.val_succ, show m + 1 - (j.val + 1) = m - j.val by omega]
      rcases split j with ⟨i, rfl⟩ | rfl
      · rw [Fin.snoc_castSucc, Fin.val_castSucc]
        exact at_tau i
      · rw [Fin.snoc_last, Fin.val_last, Nat.sub_self, pow_zero, one_mul, B_eval_zero]
        exact one_pos
  obtain ⟨σ, hσm, hσ, hfac⟩ := roots_of_signs _ hmon hdeg x hxm hxs
  have inter : ∀ i : Fin m, σ i.castSucc < τ i ∧ τ i < σ i.succ := by
    intro i
    have h1 := (hσ i.castSucc).2
    have h2 := (hσ i.succ).1
    have e1 : x i.castSucc.succ = τ i := by
      rw [hx, Fin.cons_succ, Fin.snoc_castSucc]
    have e2 : x i.succ.castSucc = τ i := by
      rw [← Fin.succ_castSucc, hx, Fin.cons_succ, Fin.snoc_castSucc]
    exact ⟨e1 ▸ h1, e2 ▸ h2⟩
  refine ⟨σ, hσm, fun i => ?_, hfac, inter⟩
  have h1 := (hσ (Fin.last m)).2
  have e : x (Fin.last m).succ = 0 := by
    rw [hx, Fin.cons_succ, Fin.snoc_last]
  rw [e] at h1
  exact (hσm.monotone (Fin.le_last i)).trans_lt h1

theorem inv_all (m : ℕ) (hm : 1 ≤ m) : ∃ τ : Fin m → ℝ, StrictMono τ ∧ (∀ i, τ i < 0) ∧
    B (m + 1) = ∏ i, (X - C (τ i)) ∧
    ∀ i : Fin m, 0 < (-1) ^ (m - 1 - i.val) * (B m).eval (τ i) := by
  induction m, hm using Nat.le_induction with
  | base =>
    refine ⟨fun _ => -1, fun i j h => ?_, fun _ => by norm_num, ?_, fun i => ?_⟩
    · exact absurd h (by rw [Subsingleton.elim i j]; exact lt_irrefl _)
    · rw [B_two]; simp
    · have : i.val = 0 := by omega
      simp [B_one, this]
  | succ m hm ih =>
    obtain ⟨τ, h1, h2, h3, h4⟩ := ih
    obtain ⟨σ, s1, s2, s3, s4⟩ := step_up m hm τ h1 h2 h3 h4
    refine ⟨σ, s1, s2, s3, fun i => ?_⟩
    have hi := i.isLt
    rw [h3, show m + 1 - 1 - i.val = m - i.val by omega]
    refine sign_prod (by omega) τ (σ i) (fun j hj => ?_) (fun j hj => ?_)
    · refine (s4 j).2.trans_le (s1.monotone ?_)
      exact Fin.le_def.2 (by simpa using hj)
    · refine lt_of_le_of_lt (s1.monotone ?_) (s4 j).1
      exact Fin.le_def.2 (by simpa using hj)

/-- **Conjecture 4.13 of Ferroni-Pagaria-Vecchi.** For `n ≥ 2` the polynomial `B_n` has `n - 1`
simple negative roots, and the roots of `B_n` strictly interlace those of `B_{n+1}`. -/
theorem conjecture_4_13 (n : ℕ) (hn : 2 ≤ n) :
    ∃ τ : Fin (n - 1) → ℝ, StrictMono τ ∧ (∀ i, τ i < 0) ∧ B n = ∏ i, (X - C (τ i)) ∧
    ∃ σ : Fin n → ℝ, StrictMono σ ∧ (∀ i, σ i < 0) ∧ B (n + 1) = ∏ i, (X - C (σ i)) ∧
      ∀ i : Fin (n - 1), σ ⟨i.val, by omega⟩ < τ i ∧ τ i < σ ⟨i.val + 1, by omega⟩ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hm : 1 ≤ m := by omega
  obtain ⟨τ, h1, h2, h3, h4⟩ := inv_all m hm
  obtain ⟨σ, s1, s2, s3, s4⟩ := step_up m hm τ h1 h2 h3 h4
  exact ⟨τ, h1, h2, h3, σ, s1, s2, s3, fun i => s4 i⟩

end TypeB

#print axioms TypeB.conjecture_4_13
