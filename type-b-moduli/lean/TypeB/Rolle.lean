import TypeB.Step1

/-!
# Step 3: `h_n` has at least `n - 1` positive zeros
-/

namespace TypeB

open Polynomial Finset Set Filter Topology

section General

variable {f f' : ℝ → ℝ}

/-- Rolle between two points where `f` is small compared with a value in between -/
theorem rolle_of_small {p c q : ℝ} (hpc : p < c) (hcq : c < q)
    (hf : ∀ x ∈ Icc p q, HasDerivAt f (f' x) x) (hc : f c ≠ 0)
    (hp : |f p| < |f c| / 2) (hq : |f q| < |f c| / 2) : ∃ x ∈ Ioo p q, f' x = 0 := by
  have hcont : ContinuousOn f (Icc p q) := fun x hx => (hf x hx).continuousAt.continuousWithinAt
  have half : ∀ e, |f e| < |f c| / 2 → f c / 2 ∈ uIcc (f e) (f c) := by
    intro e he
    rw [abs_lt] at he
    rcases lt_or_gt_of_ne hc with h | h
    · rw [abs_of_neg h] at he
      rw [Set.mem_uIcc]; right; constructor <;> linarith
    · rw [abs_of_pos h] at he
      rw [Set.mem_uIcc]; left; constructor <;> linarith
  have hne : f c / 2 ≠ f c := fun h => hc (by linarith)
  obtain ⟨x, hx, hfx⟩ := intermediate_value_uIcc (a := p) (b := c)
    (hcont.mono (by rw [uIcc_of_le hpc.le]; exact Icc_subset_Icc_right hcq.le)) (half p hp)
  obtain ⟨y, hy, hfy⟩ := intermediate_value_uIcc (a := q) (b := c)
    (hcont.mono (by rw [uIcc_of_ge hcq.le]; exact Icc_subset_Icc_left hpc.le)) (half q hq)
  rw [uIcc_of_le hpc.le] at hx
  rw [uIcc_of_ge hcq.le] at hy
  have hxc : x < c := lt_of_le_of_ne hx.2 fun h => hne (by rw [h] at hfx; exact hfx.symm)
  have hcy : c < y := lt_of_le_of_ne hy.1 fun h => hne (by rw [← h] at hfy; exact hfy.symm)
  obtain ⟨z, hz, hz'⟩ := exists_hasDerivAt_eq_zero (f := f) (f' := f') (a := x) (b := y)
    (hxc.trans hcy) (hcont.mono (Icc_subset_Icc hx.1 hy.2)) (hfx.trans hfy.symm)
    (fun t ht => hf t ⟨hx.1.trans ht.1.le, ht.2.le.trans hy.2⟩)
  exact ⟨z, ⟨hx.1.trans_lt hz.1, hz.2.trans_le hy.2⟩, hz'⟩

theorem small_right_of_tendsto {lo c ε : ℝ} (h : Tendsto f (𝓝[>] lo) (𝓝 0)) (hc : lo < c)
    (hε : 0 < ε) : ∃ p ∈ Ioo lo c, |f p| < ε := by
  have h1 : ∀ᶠ x in 𝓝[>] lo, |f x| < ε := by
    have := h.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const hε
  obtain ⟨p, hp, hp'⟩ := (h1.and (Ioo_mem_nhdsGT hc)).exists
  exact ⟨p, hp', hp⟩

theorem small_atTop_of_tendsto {c ε : ℝ} (h : Tendsto f atTop (𝓝 0)) (hε : 0 < ε) :
    ∃ q, c < q ∧ |f q| < ε := by
  have h1 : ∀ᶠ x in atTop, |f x| < ε := by
    have := h.abs
    rw [abs_zero] at this
    exact this.eventually_lt_const hε
  obtain ⟨q, hq, hq'⟩ := (h1.and (eventually_gt_atTop c)).exists
  exact ⟨q, hq', hq⟩

/-- a zero of `f'` between a left end where `f → 0` and a zero of `f` -/
theorem rolle_left {lo z : ℝ} (hlo : lo < z) (h : Tendsto f (𝓝[>] lo) (𝓝 0))
    (hf : ∀ x, lo < x → HasDerivAt f (f' x) x) (hz : f z = 0)
    (hne : ∃ c ∈ Ioo lo z, f c ≠ 0) : ∃ x ∈ Ioo lo z, f' x = 0 := by
  obtain ⟨c, hc, hfc⟩ := hne
  have hε : 0 < |f c| / 2 := by have := abs_pos.2 hfc; linarith
  obtain ⟨p, hp, hfp⟩ := small_right_of_tendsto h hc.1 hε
  obtain ⟨x, hx, hx'⟩ := rolle_of_small hp.2 hc.2 (fun x hx => hf x (hp.1.trans_le hx.1))
    hfc hfp (by rw [hz, abs_zero]; exact hε)
  exact ⟨x, ⟨hp.1.trans hx.1, hx.2⟩, hx'⟩

/-- zeros of `f'` interlacing the zeros of `f` -/
theorem rolle_many (hinf : Tendsto f atTop (𝓝 0))
    (hne : ∀ a b : ℝ, 0 ≤ a → a < b → ∃ c ∈ Ioo a b, f c ≠ 0)
    (hf : ∀ x, 0 < x → HasDerivAt f (f' x) x) (Z : Finset ℝ) :
    ∀ lo, 0 ≤ lo → Tendsto f (𝓝[>] lo) (𝓝 0) → (∀ z ∈ Z, lo < z ∧ f z = 0) →
      ∃ Z' : Finset ℝ, Z'.card = Z.card + 1 ∧ (∀ x ∈ Z', lo < x ∧ f' x = 0) ∧
        (∀ x ∈ Z', x ∉ Z) := by
  induction Z using Finset.induction_on_min with
  | empty =>
    intro lo h0 hlo _
    obtain ⟨c, hc, hfc⟩ := hne lo (lo + 1) h0 (by linarith)
    have hε : 0 < |f c| / 2 := by have := abs_pos.2 hfc; linarith
    obtain ⟨p, hp, hfp⟩ := small_right_of_tendsto hlo hc.1 hε
    obtain ⟨q, hq, hfq⟩ := small_atTop_of_tendsto (c := c) hinf hε
    obtain ⟨x, hx, hx'⟩ := rolle_of_small hp.2 hq
      (fun x hx => hf x ((h0.trans_lt hp.1).trans_le hx.1)) hfc hfp hfq
    refine ⟨{x}, by simp, fun y hy => ?_, by simp⟩
    rw [Finset.mem_singleton] at hy
    subst hy
    exact ⟨hp.1.trans hx.1, hx'⟩
  | insert z Z hz ih =>
    intro lo h0 hlo hZ
    have hzm := hZ z (Finset.mem_insert_self _ _)
    have hzpos : 0 < z := h0.trans_lt hzm.1
    have hcz : Tendsto f (𝓝[>] z) (𝓝 0) := by
      have := (hf z hzpos).continuousAt.tendsto
      rw [hzm.2] at this
      exact this.mono_left nhdsWithin_le_nhds
    obtain ⟨Z', hc, hZ', hdis⟩ := ih z hzpos.le hcz
      fun w hw => ⟨hz w hw, (hZ w (Finset.mem_insert_of_mem hw)).2⟩
    obtain ⟨x, hx, hx'⟩ := rolle_left hzm.1 hlo (fun t ht => hf t (h0.trans_lt ht)) hzm.2
      (hne lo z h0 hzm.1)
    have hzZ : z ∉ Z := fun h => lt_irrefl z (hz z h)
    have hxZ' : x ∉ Z' := fun h => lt_irrefl z ((hZ' x h).1.trans hx.2)
    refine ⟨insert x Z', ?_, fun y hy => ?_, fun y hy => ?_⟩
    · rw [card_insert_of_notMem hxZ', hc, card_insert_of_notMem hzZ]
    · rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hx.1, hx'⟩
      · exact ⟨hzm.1.trans (hZ' y hy).1, (hZ' y hy).2⟩
    · rw [Finset.mem_insert, not_or]
      rcases Finset.mem_insert.1 hy with rfl | hy
      · exact ⟨hx.2.ne, fun h => lt_irrefl z ((hz y h).trans hx.2)⟩
      · exact ⟨(hZ' y hy).1.ne', hdis y hy⟩

end General

variable {s : ℝ} (hs : 0 < s)
include hs

theorem F_eq_zero_iff {n : ℕ} (hn : 1 ≤ n) {w : ℝ} (hw : 0 < w) :
    F s n w = 0 ↔ (N s n).eval w = 0 := by
  have h1 : w + s ≠ 0 := by positivity
  have h2 : w ^ 2 + s ≠ 0 := by positivity
  have hg := (g_pos hs hw).ne'
  unfold F H
  rw [if_neg (by omega)]
  simp [hg, h1, h2, hw.ne']

theorem F_ne_somewhere {n : ℕ} (hn : 1 ≤ n) (a b : ℝ) (ha : 0 ≤ a) (hab : a < b) :
    ∃ c ∈ Ioo a b, F s n c ≠ 0 := by
  obtain ⟨c, hc, h⟩ := ((Ioo_infinite hab).sdiff (N s n).roots.toFinset.finite_toSet).nonempty
  refine ⟨c, hc, fun h0 => h ?_⟩
  rw [F_eq_zero_iff hs hn (ha.trans_lt hc.1)] at h0
  simpa using ⟨N_ne_zero hs hn, h0⟩

theorem F_tendsto_zero {n : ℕ} (hn : 1 ≤ n) : Tendsto (F s n) (𝓝[>] 0) (𝓝 0) := by
  have hH : Tendsto (H s n) (𝓝[>] 0) (𝓝 0) := by
    have e : H s n = fun w => w * (N s n).eval w / ((w + s) ^ (n + 1) * (w ^ 2 + s) ^ (n - 1)) := by
      funext w; rw [H, if_neg (by omega)]
    have cd : Continuous fun w : ℝ => (w + s) ^ (n + 1) * (w ^ 2 + s) ^ (n - 1) := by fun_prop
    have hne : ((0:ℝ) + s) ^ (n + 1) * ((0:ℝ) ^ 2 + s) ^ (n - 1) ≠ 0 := by
      refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ ?_) <;> norm_num [hs.ne']
    have hc := (continuous_id.mul (N s n).continuous).continuousAt.div cd.continuousAt
      (a := (0:ℝ)) hne
    have h0 := hc.tendsto
    simp only [Pi.div_apply, Pi.mul_apply, id_eq, zero_mul, zero_div] at h0
    rw [e]
    exact h0.mono_left nhdsWithin_le_nhds
  have hu : Tendsto (u s) (𝓝[>] 0) atTop :=
    tendsto_rpow_neg_nhdsGT_zero (neg_neg_of_pos (inv_pos.2 (k_pos hs)))
  have hg : Tendsto (g s) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun w : ℝ => (w ^ 2 + s) / (1 + s)) (𝓝[>] 0) (𝓝 ((0 ^ 2 + s) / (1 + s))) :=
      (Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds
    have h2 := hu.atTop_mul_pos (C := (0 ^ 2 + s) / (1 + s)) (by
      have : (0:ℝ) < 1 + s := by linarith
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add]
      positivity) h1
    refine h2.congr fun w => ?_
    unfold g; ring
  have hgn : Tendsto (fun w => (g s w ^ n)⁻¹) (𝓝[>] 0) (𝓝 0) :=
    tendsto_inv_atTop_zero.comp ((tendsto_pow_atTop (by omega : n ≠ 0)).comp hg)
  have := hH.mul hgn
  rw [mul_zero] at this
  exact this.congr fun w => by unfold F; rw [div_eq_mul_inv]

theorem F_tendsto_atTop {n : ℕ} (hn : 1 ≤ n) : Tendsto (F s n) atTop (𝓝 0) := by
  have hH : Tendsto (H s n) atTop (𝓝 0) := by
    set Qd : ℝ[X] := (X + C s) ^ (n + 1) * (X ^ 2 + C s) ^ (n - 1) with hQ
    have h1 : (X + C s).Monic := monic_X_add_C s
    have h2 : (X ^ 2 + C s).Monic := monic_X_pow_add_C s two_ne_zero
    have hQm : Qd.Monic := (h1.pow _).mul (h2.pow _)
    have hQd : Qd.natDegree = 3 * n - 1 := by
      rw [hQ, (h1.pow _).natDegree_mul (h2.pow _), h1.natDegree_pow, h2.natDegree_pow,
        natDegree_X_add_C, natDegree_X_pow_add_C]
      omega
    have hPd : (X * N s n).natDegree = 3 * n - 2 := by
      rw [natDegree_X_mul (N_ne_zero hs hn), (N_degree hs n hn).1]; omega
    have hdeg : (X * N s n).degree < Qd.degree := by
      rw [degree_eq_natDegree (mul_ne_zero X_ne_zero (N_ne_zero hs hn)),
        degree_eq_natDegree hQm.ne_zero, hPd, hQd]
      exact_mod_cast (show 3 * n - 2 < 3 * n - 1 by omega)
    refine (Polynomial.isLittleO_atTop_of_degree_lt _ _ hdeg).tendsto_div_nhds_zero.congr fun w => ?_
    rw [H, if_neg (by omega), hQ]
    simp
  have hb : IsBoundedUnder (· ≤ ·) atTop (norm ∘ fun w => (g s w ^ n)⁻¹) := by
    refine isBoundedUnder_of_eventually_le (a := (1 + s) ^ n) ?_
    filter_upwards [eventually_ge_atTop (1:ℝ)] with w hw
    have hw0 : 0 < w := lt_of_lt_of_le one_pos hw
    have hgp := g_pos hs hw0
    have h1s : (0:ℝ) < 1 + s := by linarith
    have hge : 1 / (1 + s) ≤ g s w := by
      unfold g
      refine div_le_div_of_nonneg_right ?_ h1s.le
      have hk := k_pos hs
      have h2 : u s w * w ^ 2 = w ^ (2 - (k s)⁻¹) := by
        unfold u
        rw [sub_eq_neg_add, Real.rpow_add hw0, Real.rpow_two]
      have h3 : (1:ℝ) ≤ w ^ (2 - (k s)⁻¹) := by
        refine Real.one_le_rpow hw ?_
        have : (k s)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hk two_pos]
          unfold k; linarith
        linarith
      have h4 := u_pos (s := s) hw0
      nlinarith [mul_pos h4 hs]
    have : (g s w)⁻¹ ≤ 1 + s := by
      rw [inv_le_comm₀ hgp h1s, ← one_div]; exact hge
    simp only [Function.comp, Real.norm_eq_abs]
    rw [abs_of_pos (inv_pos.2 (pow_pos hgp n)), ← inv_pow]
    exact pow_le_pow_left₀ (inv_pos.2 hgp).le this n
  have := hH.zero_mul_isBoundedUnder_le hb
  exact this.congr fun w => by unfold F; rw [div_eq_mul_inv]

/-- zeros of `F_{n+1}` between the zeros of `F_n` -/
theorem F_rolle {n : ℕ} (hn : 1 ≤ n) (Z : Finset ℝ) (hZ : ∀ z ∈ Z, 0 < z ∧ F s n z = 0) :
    ∃ Z' : Finset ℝ, Z'.card = Z.card + 1 ∧ (∀ x ∈ Z', 0 < x ∧ F s (n + 1) x = 0) ∧
      (∀ x ∈ Z', x ∉ Z) := by
  obtain ⟨Z', h1, h2, h3⟩ := rolle_many (f := F s n) (f' := fun w => cc s w * F s (n + 1) w)
    (F_tendsto_atTop hs hn) (F_ne_somewhere hs hn) (fun x hx => F_tower hs n x hx) Z 0 le_rfl
    (F_tendsto_zero hs hn) hZ
  refine ⟨Z', h1, fun x hx => ⟨(h2 x hx).1, ?_⟩, h3⟩
  exact (mul_eq_zero.1 (h2 x hx).2).resolve_left (cc_neg hs (h2 x hx).1).ne

/-- **Step 3** -/
theorem at_least_zeros : ∀ n, 1 ≤ n → ∃ Z : Finset ℝ, Z.card = n - 1 ∧
    ∀ z ∈ Z, 0 < z ∧ (N s n).eval z = 0 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base => exact ⟨∅, rfl, by simp⟩
  | succ n hn ih =>
    obtain ⟨Z, hc, hZ⟩ := ih
    obtain ⟨Z', h1, h2, _⟩ := F_rolle hs hn Z fun z hz =>
      ⟨(hZ z hz).1, (F_eq_zero_iff hs hn (hZ z hz).1).2 (hZ z hz).2⟩
    refine ⟨Z', by omega, fun x hx => ⟨(h2 x hx).1, ?_⟩⟩
    exact (F_eq_zero_iff hs (by omega) (h2 x hx).1).1 (h2 x hx).2

end TypeB
