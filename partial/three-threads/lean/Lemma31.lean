/-
Lemma 3.1 of three-threads.pdf with zeros counted with multiplicity, and the interleaving part of
the box lemma (Theorem 3.3).

`f ≪ g` in the paper means `N_f ≤ N_g ≤ N_f + 1`, where `N_f x` is the number of zeros of `f`
above `x`, with multiplicity (`BoxProof.N`).
-/
import BoxLemma

open Polynomial Finset

namespace BoxProof

/-! ### Alternating signs give interleaving -/

private theorem N_mul {P Q : ℝ[X]} (h : P * Q ≠ 0) (x : ℝ) : N (P * Q) x = N P x + N Q x := by
  rw [N, N, N, roots_mul h, Multiset.countP_add]

private theorem N_anti (P : ℝ[X]) {x y : ℝ} (h : x ≤ y) : N P y ≤ N P x := by
  rw [N, N, Multiset.countP_eq_card_filter, Multiset.countP_eq_card_filter]
  exact Multiset.card_le_card (Multiset.monotone_filter_right _ fun r hr => lt_of_le_of_lt h hr)

private theorem N_add_one_le (P : ℝ[X]) (hP : P ≠ 0) {x y ρ : ℝ} (hρ : P.eval ρ = 0) (hx : x < ρ)
    (hy : ρ ≤ y) : N P y + 1 ≤ N P x := by
  have hmem : ρ ∈ P.roots := (mem_roots hP).2 hρ
  have : ρ ::ₘ P.roots.filter (y < ·) ≤ P.roots.filter (x < ·) := by
    refine (Multiset.cons_le_of_notMem (fun h => ?_)).2
      ⟨Multiset.mem_filter.2 ⟨hmem, hx⟩, Multiset.monotone_filter_right _ fun r hr => ?_⟩
    · exact absurd (Multiset.mem_filter.1 h).2 (not_lt.2 hy)
    · exact lt_of_le_of_lt (hx.le.trans hy) hr
  have := Multiset.card_le_card this
  rwa [Multiset.card_cons, ← Multiset.countP_eq_card_filter,
    ← Multiset.countP_eq_card_filter] at this

private theorem neg_one_pow_eq_of {a b : ℕ} {u : ℝ} (ha : 0 < (-1 : ℝ) ^ a * u)
    (hb : 0 < (-1 : ℝ) ^ b * u) : a % 2 = b % 2 := by
  have h : (0:ℝ) < (-1) ^ (a + b) := by
    have := mul_pos ha hb
    have e : (-1 : ℝ) ^ a * u * ((-1) ^ b * u) = (-1) ^ (a + b) * u ^ 2 := by
      rw [pow_add]; ring
    rw [e] at this
    exact pos_of_mul_pos_left this (sq_nonneg _)
  rcases Nat.even_or_odd (a + b) with he | ho
  · have := Nat.even_iff.1 he; omega
  · rw [ho.neg_one_pow] at h; linarith

/-- strict alternation: `R` with simple zeros, `G` of no larger degree with positive leading
coefficient and `(-1)^(N R r) G r > 0` at every zero `r` of `R` -/
private theorem interleave_strict (R G : ℝ[X]) (hR : R ≠ 0) (hRc : R.roots.card = R.natDegree)
    (hRn : R.roots.Nodup) (hl : 0 < G.leadingCoeff) (hd : G.natDegree ≤ R.natDegree)
    (halt : ∀ r ∈ R.roots, 0 < (-1 : ℝ) ^ (N R r) * G.eval r) :
    G.Splits ∧ ∀ x, R.eval x ≠ 0 → G.eval x ≠ 0 → N G x ≤ N R x ∧ N R x ≤ N G x + 1 := by
  have hG : G ≠ 0 := by rintro rfl; simp at hl
  set S := R.roots.toFinset with hS
  have hSv : S.val = R.roots := by rw [hS, Multiset.toFinset_val, hRn.dedup]
  have hScard : S.card = R.natDegree := by rw [← hRc, ← hSv]; rfl
  have memS : ∀ {r}, r ∈ S ↔ r ∈ R.roots := fun {r} => Multiset.mem_toFinset
  have NR : ∀ x, N R x = (S.filter (x < ·)).card := fun x => by
    rw [N, Multiset.countP_eq_card_filter, ← hSv, ← filter_val]
    rfl
  -- the next zero of `R` above a zero
  have next : ∀ r ∈ S, (S.filter (r < ·)).Nonempty →
      ∃ s ∈ S, r < s ∧ N R r = N R s + 1 := by
    intro r _ hne
    obtain ⟨s, hs, hmin⟩ := (S.filter (r < ·)).exists_min_image id hne
    obtain ⟨hsS, hrs⟩ := mem_filter.1 hs
    refine ⟨s, hsS, hrs, ?_⟩
    have e : S.filter (r < ·) = insert s (S.filter (s < ·)) := by
      ext t
      simp only [mem_insert, mem_filter]
      constructor
      · rintro ⟨ht, hrt⟩
        rcases eq_or_lt_of_le (hmin t (mem_filter.2 ⟨ht, hrt⟩)) with h | h
        · exact Or.inl h.symm
        · exact Or.inr ⟨ht, h⟩
      · rintro (rfl | ⟨ht, hst⟩)
        · exact ⟨hsS, hrs⟩
        · exact ⟨ht, hrs.trans hst⟩
    rw [NR, NR, e, card_insert_of_notMem]
    simp
  -- a zero of `G` between neighbouring zeros of `R`
  have gap : ∀ r ∈ S, ∀ s ∈ S, r < s → N R r = N R s + 1 → ∃ ρ, r < ρ ∧ ρ < s ∧ G.eval ρ = 0 := by
    intro r hr s hs hrs hN
    have h1 := halt r (memS.1 hr)
    have h2 := halt s (memS.1 hs)
    rw [hN, pow_succ] at h1
    have h3 : G.eval r * G.eval s < 0 := by
      have := mul_pos h1 h2
      have e : (-1 : ℝ) ^ (N R s) * -1 * G.eval r * ((-1) ^ (N R s) * G.eval s) =
          -(((-1 : ℝ) ^ (N R s)) ^ 2 * (G.eval r * G.eval s)) := by ring
      rw [e, ← pow_mul, mul_comm (N R s), pow_mul, neg_one_sq, one_pow, one_mul] at this
      linarith
    obtain ⟨ρ, ⟨hρ1, hρ2⟩, hρ⟩ : ∃ ρ ∈ Set.Ioo r s, G.eval ρ = 0 := by
      have hc : ContinuousOn (fun t => G.eval t) (Set.Icc r s) := G.continuousOn
      rcases mul_neg_iff.1 h3 with ⟨a, b⟩ | ⟨a, b⟩
      · exact intermediate_value_Ioo' hrs.le hc ⟨b, a⟩
      · exact intermediate_value_Ioo hrs.le hc ⟨a, b⟩
    exact ⟨ρ, hρ1, hρ2, hρ⟩
  have hsplit : G.Splits := by
    refine splits_iff_card_roots.2 ?_
    have pick : ∀ r ∈ S.filter (fun r => (S.filter (r < ·)).Nonempty), ∃ ρ, G.eval ρ = 0 ∧ r < ρ ∧
        ∀ s ∈ S, r < s → ρ < s := by
      intro r hr
      obtain ⟨hrS, hne⟩ := mem_filter.1 hr
      obtain ⟨s, hsS, hrs, hN⟩ := next r hrS hne
      obtain ⟨ρ, h1, h2, h3⟩ := gap r hrS s hsS hrs hN
      refine ⟨ρ, h3, h1, fun t ht hrt => h2.trans_le (le_of_not_gt fun hts => ?_)⟩
      have : insert t (S.filter (s < ·)) ⊆ S.filter (r < ·) := by
        intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact mem_filter.2 ⟨ht, hrt⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hu).1, hrs.trans (mem_filter.1 hu).2⟩
      have h4 := card_le_card this
      rw [card_insert_of_notMem (fun h => absurd (mem_filter.1 h).2 (not_lt.2 hts.le))] at h4
      have h5 : insert s (S.filter (s < ·)) ⊆ S.filter (t < ·) := by
        intro u hu
        rcases mem_insert.1 hu with rfl | hu
        · exact mem_filter.2 ⟨hsS, hts⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hu).1, hts.trans (mem_filter.1 hu).2⟩
      have h6 := card_le_card h5
      rw [card_insert_of_notMem (by simp)] at h6
      have h7 : (S.filter (t < ·)).card < (S.filter (r < ·)).card := by
        refine card_lt_card ⟨fun u hu => ?_, fun h => ?_⟩
        · exact mem_filter.2 ⟨(mem_filter.1 hu).1, hrt.trans (mem_filter.1 hu).2⟩
        · have := h (mem_filter.2 ⟨ht, hrt⟩)
          exact lt_irrefl _ (mem_filter.1 this).2
      rw [NR, NR] at hN
      omega
    choose! f hf0 hf1 hf2 using pick
    set D := S.filter (fun r => (S.filter (r < ·)).Nonempty) with hD
    set W := D.image f with hW
    have hWc : W.card = D.card := by
      refine card_image_of_injOn fun a ha b hb hab => ?_
      rcases lt_trichotomy a b with h | h | h
      · have := hf2 a ha b (mem_filter.1 hb).1 h
        rw [hab] at this
        exact absurd (hf1 b hb) (not_lt.2 this.le)
      · exact h
      · have := hf2 b hb a (mem_filter.1 ha).1 h
        rw [← hab] at this
        exact absurd (hf1 a ha) (not_lt.2 this.le)
    have hDc : S.card ≤ D.card + 1 := by
      rcases S.eq_empty_or_nonempty with h | h
      · simp [h]
      · have : S ⊆ insert (S.max' h) D := by
          intro r hr
          rcases eq_or_lt_of_le (S.le_max' r hr) with e | e
          · exact mem_insert.2 (Or.inl e)
          · exact mem_insert_of_mem (mem_filter.2
              ⟨hr, ⟨_, mem_filter.2 ⟨S.max'_mem h, e⟩⟩⟩)
        exact (card_le_card this).trans (card_insert_le _ _)
    refine splits_of_roots hG W (fun w hw => ?_) (by omega)
    obtain ⟨r, hr, rfl⟩ := mem_image.1 hw
    exact hf0 r hr
  refine ⟨hsplit, ?_⟩
  have hGdeg : ∀ x, N G x ≤ S.card := fun x =>
    (Multiset.countP_le_card _ _).trans ((card_roots' G).trans (hScard ▸ hd))
  have hGr : ∀ r ∈ S, G.eval r ≠ 0 := by
    intro r hr h
    have := halt r (memS.1 hr)
    rw [h, mul_zero] at this
    exact lt_irrefl _ this
  have par : ∀ r ∈ S, N G r % 2 = N R r % 2 := fun r hr =>
    neg_one_pow_eq_of (sign_eval hsplit hl (hGr r hr)) (halt r (memS.1 hr))
  have step : ∀ r ∈ S, ∀ s ∈ S, r < s → N R r = N R s + 1 → N G s + 1 ≤ N G r := by
    intro r hr s hs hrs hN
    obtain ⟨ρ, h1, h2, h3⟩ := gap r hr s hs hrs hN
    exact N_add_one_le G hG h3 h1 h2.le
  have low : ∀ n, ∀ r ∈ S, N R r = n → n ≤ N G r := by
    intro n
    induction n with
    | zero => intros; omega
    | succ n ih =>
      intro r hr hn
      have hne : (S.filter (r < ·)).Nonempty := card_pos.1 (by rw [← NR]; omega)
      obtain ⟨s, hs, hrs, hN⟩ := next r hr hne
      have := ih s hs (by omega)
      have := step r hr s hs hrs hN
      omega
  have NRlt : ∀ r ∈ S, N R r < S.card := by
    intro r hr
    rw [NR]
    refine card_lt_card ⟨filter_subset _ _, fun h => ?_⟩
    exact lt_irrefl _ (mem_filter.1 (h hr)).2
  have high : ∀ k, ∀ r ∈ S, N R r + k + 1 = S.card → N G r ≤ N R r := by
    intro k
    induction k with
    | zero =>
      intro r hr hk
      have := hGdeg r
      have := par r hr
      omega
    | succ k ih =>
      intro r hr hk
      -- the next zero of `R` below `r`
      have hne : (S.filter (· < r)).Nonempty := by
        by_contra h
        rw [not_nonempty_iff_eq_empty, filter_eq_empty_iff] at h
        have : S.erase r ⊆ S.filter (r < ·) := by
          intro t ht
          obtain ⟨htr, htS⟩ := mem_erase.1 ht
          exact mem_filter.2 ⟨htS, lt_of_le_of_ne (not_lt.1 (h htS)) (Ne.symm htr)⟩
        have := card_le_card this
        rw [card_erase_of_mem hr, ← NR] at this
        omega
      obtain ⟨s, hs, hmax⟩ := (S.filter (· < r)).exists_max_image id hne
      obtain ⟨hsS, hsr⟩ := mem_filter.1 hs
      have hN : N R s = N R r + 1 := by
        have e : S.filter (s < ·) = insert r (S.filter (r < ·)) := by
          ext t
          simp only [mem_insert, mem_filter]
          constructor
          · rintro ⟨ht, hst⟩
            rcases lt_trichotomy t r with h | h | h
            · exact absurd (hmax t (mem_filter.2 ⟨ht, h⟩)) (not_le.2 hst)
            · exact Or.inl h
            · exact Or.inr ⟨ht, h⟩
          · rintro (rfl | ⟨ht, hrt⟩)
            · exact ⟨hr, hsr⟩
            · exact ⟨ht, hsr.trans hrt⟩
        rw [NR, NR, e, card_insert_of_notMem]
        simp
      have := ih s hsS (by omega)
      have := step s hsS r hr hsr hN
      omega
  have eq : ∀ r ∈ S, N G r = N R r := fun r hr => by
    have h1 := low _ r hr rfl
    have h2 := NRlt r hr
    have h3 := high (S.card - N R r - 1) r hr (by omega)
    omega
  intro x hx _
  have hxS : x ∉ S := fun h => hx (mem_roots'.1 (memS.1 h)).2
  have upper : N G x ≤ N R x := by
    rcases (S.filter (· < x)).eq_empty_or_nonempty with h | h
    · have : S.filter (x < ·) = S := by
        refine filter_true_of_mem fun t ht => ?_
        rcases lt_trichotomy x t with h' | h' | h'
        · exact h'
        · exact absurd (h' ▸ ht) hxS
        · exact absurd (mem_filter.2 ⟨ht, h'⟩) (h ▸ notMem_empty t)
      rw [NR, this]
      exact hGdeg x
    · obtain ⟨s, hs, hmax⟩ := (S.filter (· < x)).exists_max_image id h
      obtain ⟨hsS, hsx⟩ := mem_filter.1 hs
      have : S.filter (s < ·) = S.filter (x < ·) := by
        refine filter_congr fun t ht => ⟨fun hst => ?_, fun hxt => hsx.trans hxt⟩
        rcases lt_trichotomy x t with h' | h' | h'
        · exact h'
        · exact absurd (h' ▸ ht) hxS
        · exact absurd (hmax t (mem_filter.2 ⟨ht, h'⟩)) (not_le.2 hst)
      have h1 := N_anti G hsx.le
      rw [eq s hsS, NR s, this, ← NR] at h1
      exact h1
  refine ⟨upper, ?_⟩
  rcases (S.filter (x < ·)).eq_empty_or_nonempty with h | h
  · rw [NR, h, card_empty]; omega
  · obtain ⟨s, hs, hmin⟩ := (S.filter (x < ·)).exists_min_image id h
    obtain ⟨hsS, hxs⟩ := mem_filter.1 hs
    have e : S.filter (x < ·) = insert s (S.filter (s < ·)) := by
      ext t
      simp only [mem_insert, mem_filter]
      constructor
      · rintro ⟨ht, hxt⟩
        rcases eq_or_lt_of_le (hmin t (mem_filter.2 ⟨ht, hxt⟩)) with h' | h'
        · exact Or.inl h'.symm
        · exact Or.inr ⟨ht, h'⟩
      · rintro (rfl | ⟨ht, hst⟩)
        · exact ⟨hsS, hxs⟩
        · exact ⟨ht, hxs.trans hst⟩
    have h1 := N_anti G hxs.le
    rw [eq s hsS, NR s] at h1
    rw [NR x, e, card_insert_of_notMem (by simp)]
    omega

/-- weak alternation is enough: a common zero can be divided out of both -/
theorem interleave_of_alternating (R G : ℝ[X]) (hR : R ≠ 0) (hRc : R.roots.card = R.natDegree)
    (hRn : R.roots.Nodup) (hl : 0 < G.leadingCoeff) (hd : G.natDegree ≤ R.natDegree)
    (halt : ∀ r ∈ R.roots, 0 ≤ (-1 : ℝ) ^ (N R r) * G.eval r) :
    G.Splits ∧ ∀ x, R.eval x ≠ 0 → G.eval x ≠ 0 → N G x ≤ N R x ∧ N R x ≤ N G x + 1 := by
  induction h : R.natDegree using Nat.strong_induction_on generalizing R G with
  | _ n ih =>
    by_cases hs : ∀ r ∈ R.roots, G.eval r ≠ 0
    · refine interleave_strict R G hR hRc hRn hl hd fun r hr => ?_
      exact lt_of_le_of_ne (halt r hr) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (hs r hr)).symm
    · push_neg at hs
      obtain ⟨r, hr, hGr⟩ := hs
      have hG : G ≠ 0 := by rintro rfl; simp at hl
      obtain ⟨R', hR'⟩ := dvd_iff_isRoot.2 (show R.IsRoot r from (mem_roots'.1 hr).2)
      obtain ⟨G', hG'⟩ := dvd_iff_isRoot.2 (show G.IsRoot r from hGr)
      have hR'0 : R' ≠ 0 := by rintro rfl; exact hR (by simpa using hR')
      have hG'0 : G' ≠ 0 := by rintro rfl; exact hG (by simpa using hG')
      have hroots : R.roots = r ::ₘ R'.roots := by
        conv_lhs => rw [hR']
        rw [roots_mul (hR' ▸ hR), roots_X_sub_C, Multiset.singleton_add]
      have hRdeg : R.natDegree = R'.natDegree + 1 := by
        rw [hR', natDegree_mul (X_sub_C_ne_zero r) hR'0, natDegree_X_sub_C, add_comm]
      have hGdeg : G.natDegree = G'.natDegree + 1 := by
        rw [hG', natDegree_mul (X_sub_C_ne_zero r) hG'0, natDegree_X_sub_C, add_comm]
      have hR'c : R'.roots.card = R'.natDegree := by
        have := hRc
        rw [hroots, Multiset.card_cons, hRdeg] at this
        omega
      have hR'n : r ∉ R'.roots ∧ R'.roots.Nodup := by
        have := hRn
        rwa [hroots, Multiset.nodup_cons] at this
      have hG'l : 0 < G'.leadingCoeff := by
        have := hl
        rwa [hG', leadingCoeff_mul, leadingCoeff_X_sub_C, one_mul] at this
      have NR : ∀ x, N R x = N R' x + if x < r then 1 else 0 := fun x => by
        rw [N, N, hroots, Multiset.countP_cons]
      have halt' : ∀ s ∈ R'.roots, 0 ≤ (-1 : ℝ) ^ (N R' s) * G'.eval s := by
        intro s hs'
        have h1 := halt s (by rw [hroots]; exact Multiset.mem_cons_of_mem hs')
        have hsr : s ≠ r := fun e => hR'n.1 (e ▸ hs')
        rw [NR, hG', eval_mul, eval_sub, eval_X, eval_C] at h1
        rcases lt_or_gt_of_ne hsr with h2 | h2
        · rw [if_pos h2, pow_succ] at h1
          have e : (-1 : ℝ) ^ N R' s * -1 * ((s - r) * G'.eval s) =
              (r - s) * ((-1) ^ N R' s * G'.eval s) := by ring
          rw [e] at h1
          exact nonneg_of_mul_nonneg_right h1 (sub_pos.2 h2)
        · rw [if_neg (not_lt.2 h2.le), add_zero, mul_left_comm] at h1
          exact nonneg_of_mul_nonneg_right h1 (sub_pos.2 h2)
      obtain ⟨sp, hN⟩ := ih R'.natDegree (by omega) R' G' hR'0 hR'c hR'n.2 hG'l (by omega) halt' rfl
      refine ⟨by rw [hG']; exact (Splits.X_sub_C r).mul sp, fun x hx hGx => ?_⟩
      rw [hR', eval_mul, mul_ne_zero_iff] at hx
      rw [hG', eval_mul, mul_ne_zero_iff] at hGx
      have h1 := hN x hx.2 hGx.2
      have e1 : N G x = N G' x + if x < r then 1 else 0 := by
        have hr' : G.roots = r ::ₘ G'.roots := by
          conv_lhs => rw [hG']
          rw [roots_mul (hG' ▸ hG), roots_X_sub_C, Multiset.singleton_add]
        rw [N, N, hr', Multiset.countP_cons]
      rw [NR, e1]
      omega

/-! ### Lemma 3.1 -/

/-- multiplying the values by `m + a` acts on the numerator by `step`, for any sequence of values -/
theorem step_series (d : ℕ) (a : ℝ) (P : ℝ[X]) (g : ℕ → ℝ)
    (h : (P : PowerSeries ℝ) = (1 - PowerSeries.X) ^ (d + 1) * PowerSeries.mk g) :
    (step d a P : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ (d + 2) * PowerSeries.mk fun m => ((m : ℝ) + a) * g m := by
  set S := PowerSeries.mk g with hS
  have hmk : PowerSeries.mk (fun m => ((m : ℝ) + a) * g m) =
      PowerSeries.C a * S + PowerSeries.X * PowerSeries.derivative S := by
    ext m
    rw [PowerSeries.coeff_mk, map_add, PowerSeries.coeff_C_mul]
    cases m with
    | zero => simp [hS]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      simp only [hS, PowerSeries.coeff_mk]
      push_cast
      ring
  have hD : (derivative P : PowerSeries ℝ) =
      (1 - PowerSeries.X) ^ (d + 1) * PowerSeries.derivative S -
        (d + 1 : PowerSeries ℝ) * (1 - PowerSeries.X) ^ d * S := by
    rw [← PowerSeries.derivative_coe, h, Derivation.leibniz, PowerSeries.derivative_pow]
    simp only [map_sub, Derivation.map_one_eq_zero, PowerSeries.derivative_X, smul_eq_mul]
    push_cast
    ring
  have hC : ((C (d + 1 : ℝ) : ℝ[X]) : PowerSeries ℝ) = (d + 1 : PowerSeries ℝ) := by
    rw [Polynomial.coe_C]
    simp [map_add, map_natCast]
  rw [step, hmk]
  simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_X, hD, h, hC, Polynomial.coe_C]
  ring

variable {d : ℕ} {a : ℝ} {P : ℝ[X]}

/-- nonzero, nonnegative coefficients, all zeros real (of any multiplicity) -/
structure Real0 (P : ℝ[X]) : Prop where
  ne : P ≠ 0
  nonneg : ∀ i, 0 ≤ P.coeff i
  splits : P.Splits

theorem Real0.lc_pos (h : Real0 P) : 0 < P.leadingCoeff :=
  lt_of_le_of_ne (h.nonneg _) (Ne.symm (leadingCoeff_ne_zero.2 h.ne))

theorem Real0.root_nonpos (h : Real0 P) {r : ℝ} (hr : r ∈ P.roots) : r ≤ 0 := by
  by_contra hc
  have hx := not_le.1 hc
  have : 0 < P.eval r := by
    rw [eval_eq_sum_range]
    refine sum_pos' (fun i _ => mul_nonneg (h.nonneg i) (pow_nonneg hx.le _))
      ⟨P.natDegree, self_mem_range_succ _, mul_pos h.lc_pos (pow_pos hx _)⟩
  rw [(mem_roots'.1 hr).2] at this
  exact lt_irrefl _ this

/-- the step preserves real zeros, and the number of zeros above a generic negative point grows
by `0` or `1` -/
private theorem step_real_generic (h : Real0 P) (ha : 0 ≤ a) (hd : (P.natDegree : ℝ) + a ≤ d + 1) :
    Real0 (step d a P) ∧ ∀ x < 0, P.eval x ≠ 0 → (step d a P).eval x ≠ 0 →
      N P x ≤ N (step d a P) x ∧ N (step d a P) x ≤ N P x + 1 := by
  set s := P.roots.toFinset with hs
  set k : ℝ → ℕ := fun r => P.roots.count r with hk
  have hk1 : ∀ r ∈ s, 1 ≤ k r := fun r hr =>
    Multiset.count_pos.2 (Multiset.mem_toFinset.1 hr)
  set D : ℝ[X] := ∏ r ∈ s, (X - C r) ^ (k r - 1) with hD
  set R : ℝ[X] := ∏ r ∈ s, (X - C r) with hR
  set S : ℝ[X] := ∑ r ∈ s, C (k r : ℝ) * ∏ j ∈ s.erase r, (X - C j) with hSdef
  set c := P.leadingCoeff with hc
  have hc0 : 0 < c := h.lc_pos
  have pow_split : ∀ r ∈ s, (X - C r : ℝ[X]) ^ k r = (X - C r) ^ (k r - 1) * (X - C r) := by
    intro r hr
    rw [← pow_succ, Nat.sub_add_cancel (hk1 r hr)]
  have hP : P = C c * (D * R) := by
    conv_lhs => rw [h.splits.eq_prod_roots]
    rw [hc, hD, hR, ← prod_mul_distrib, prod_multiset_map_count]
    exact congrArg _ (prod_congr rfl pow_split)
  have hder : derivative P = C c * (D * S) := by
    have e : D * R = ∏ r ∈ s, (X - C r) ^ k r := by
      rw [hD, hR, ← prod_mul_distrib]
      exact (prod_congr rfl pow_split).symm
    conv_lhs => rw [hP, e]
    rw [derivative_C_mul, derivative_prod_finset, hSdef, mul_sum s _ D]
    congr 1
    refine sum_congr rfl fun r hr => ?_
    have e2 : D = (X - C r) ^ (k r - 1) * ∏ j ∈ s.erase r, (X - C j) ^ (k j - 1) :=
      (mul_prod_erase s (fun j => (X - C j) ^ (k j - 1)) hr).symm
    have e3 : ∏ j ∈ s.erase r, (X - C j) ^ k j =
        (∏ j ∈ s.erase r, (X - C j) ^ (k j - 1)) * ∏ j ∈ s.erase r, (X - C j) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl fun j hj => pow_split j (mem_of_mem_erase hj)
    rw [derivative_X_sub_C_pow, e2, e3]
    ring
  set G : ℝ[X] := C c * (C a * (1 - X) * R + C (d + 1 : ℝ) * X * R + X * (1 - X) * S) with hG
  have hstep : step d a P = D * G := by
    rw [step, hder, hG]
    conv_lhs => rw [hP]
    ring
  have hDm : D.Monic := monic_prod_of_monic _ _ fun r _ => (monic_X_sub_C r).pow _
  have hRm : R.Monic := monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have hDs : D.Splits := Splits.prod fun r _ => (Splits.X_sub_C r).pow _
  have hRr : R.roots = s.val := by rw [hR, roots_prod_X_sub_C]
  have hRdeg : R.natDegree = s.card := by rw [hR, natDegree_finset_prod_X_sub_C_eq_card]
  have hZne : step d a P ≠ 0 := step_ne h.nonneg h.ne ha hd
  have hZnn : ∀ i, 0 ≤ (step d a P).coeff i := step_nonneg h.nonneg ha hd
  have hG0 : G ≠ 0 := by
    intro e
    exact hZne (by rw [hstep, e, mul_zero])
  have hGl : 0 < G.leadingCoeff := by
    have : (step d a P).leadingCoeff = G.leadingCoeff := by
      rw [hstep, leadingCoeff_mul, hDm.leadingCoeff, one_mul]
    rw [← this]
    exact lt_of_le_of_ne (hZnn _) (Ne.symm (leadingCoeff_ne_zero.2 hZne))
  have hDG : (step d a P).natDegree = D.natDegree + G.natDegree := by
    rw [hstep, natDegree_mul hDm.ne_zero hG0]
  have hPdeg : P.natDegree = D.natDegree + s.card := by
    conv_lhs => rw [hP]
    rw [natDegree_C_mul hc0.ne', natDegree_mul hDm.ne_zero hRm.ne_zero, hRdeg]
  have hGdeg : G.natDegree ≤ s.card + 1 := by
    have h1 : (step d a P).natDegree ≤ P.natDegree + 1 := by
      refine natDegree_le_iff_coeff_eq_zero.2 fun i hi => ?_
      obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      rw [coeff_step_succ, coeff_eq_zero_of_natDegree_lt (by omega),
        coeff_eq_zero_of_natDegree_lt (show P.natDegree < j by omega)]
      ring
    omega
  have hs0 : ∀ r ∈ s, r ≤ 0 := fun r hr => h.root_nonpos (Multiset.mem_toFinset.1 hr)
  -- the value of `G` at a zero of `P`
  have NR : ∀ x, N R x = (s.filter (x < ·)).card := fun x => by
    rw [N, Multiset.countP_eq_card_filter, hRr, ← filter_val]
    rfl
  have sgnR : ∀ r ∈ s, 0 < (-1 : ℝ) ^ (N R r) * ∏ j ∈ s.erase r, (r - j) := by
    intro r hr
    have h1 := sign_prod (s.erase r).val r fun j hj => (mem_erase.1 hj).1
    have e : (s.erase r).val.countP (r < ·) = N R r := by
      rw [NR, Multiset.countP_eq_card_filter, ← filter_val, filter_erase,
        erase_of_notMem (fun h => lt_irrefl _ (mem_filter.1 h).2)]
      rfl
    rwa [e] at h1
  have evalS : ∀ r ∈ s, S.eval r = k r * ∏ j ∈ s.erase r, (r - j) := by
    intro r hr
    rw [hSdef, eval_finsetSum, sum_eq_single r]
    · simp [eval_prod]
    · intro j _ hjr
      rw [eval_mul, eval_prod,
        prod_eq_zero (i := r) (mem_erase.2 ⟨Ne.symm hjr, hr⟩) (by simp), mul_zero]
    · exact fun h => absurd hr h
  have evalR : ∀ r ∈ s, R.eval r = 0 := by
    intro r hr
    rw [hR, eval_prod]
    exact prod_eq_zero hr (by simp)
  have evalG : ∀ r ∈ s, G.eval r = c * (r * (1 - r)) * (k r * ∏ j ∈ s.erase r, (r - j)) := by
    intro r hr
    rw [hG]
    simp only [eval_mul, eval_add, eval_C, eval_sub, eval_one, eval_X, evalR r hr, evalS r hr]
    ring
  have altG : ∀ r ∈ s, r < 0 → 0 < (-1 : ℝ) ^ (N R r + 1) * G.eval r := by
    intro r hr hr0
    have hkr : (0:ℝ) < k r := by exact_mod_cast hk1 r hr
    have h1 : 0 < c * (-r * (1 - r)) * k r :=
      mul_pos (mul_pos hc0 (mul_pos (neg_pos.2 hr0) (by linarith))) hkr
    have := mul_pos h1 (sgnR r hr)
    rw [evalG r hr, pow_succ]
    linear_combination this
  -- split or not according to whether `0` is a zero of `P`
  have main : G.Splits ∧ ∀ x < 0, R.eval x ≠ 0 → G.eval x ≠ 0 →
      N R x ≤ N G x ∧ N G x ≤ N R x + 1 := by
    by_cases h0 : (0:ℝ) ∈ s
    · set R0 : ℝ[X] := ∏ r ∈ s.erase 0, (X - C r) with hR0
      have hRX : R = X * R0 := by
        rw [hR, hR0, ← mul_prod_erase s (fun r => X - C r) h0, C_0, sub_zero]
      have hSX : ∃ T : ℝ[X], S = C (k 0 : ℝ) * R0 + X * T := by
        refine ⟨∑ r ∈ s.erase 0, C (k r : ℝ) * ∏ j ∈ (s.erase r).erase 0, (X - C j), ?_⟩
        rw [hSdef, ← add_sum_erase s _ h0, ← hR0, mul_sum]
        refine congrArg _ (sum_congr rfl fun r hr => ?_)
        have h0r : (0:ℝ) ∈ s.erase r := mem_erase.2 ⟨Ne.symm (mem_erase.1 hr).1, h0⟩
        rw [← mul_prod_erase (s.erase r) (fun j => X - C j) h0r, C_0, sub_zero]
        ring
      obtain ⟨T, hT⟩ := hSX
      set H : ℝ[X] := C c * (C a * (1 - X) * R0 + C (d + 1 : ℝ) * X * R0 + (1 - X) * S) with hH
      have hGX : G = X * H := by rw [hG, hH, hRX]; ring
      have hH0 : H ≠ 0 := by rintro e; exact hG0 (by rw [hGX, e, mul_zero])
      have hR0m : R0.Monic := monic_prod_of_monic _ _ fun r _ => monic_X_sub_C r
      have hRroots : R.roots = 0 ::ₘ R0.roots := by
        rw [hRX, roots_mul (mul_ne_zero X_ne_zero hR0m.ne_zero), roots_X, Multiset.singleton_add]
      have NRX : ∀ x < 0, N R x = N R x := fun _ _ => rfl
      have hR0pos : 0 < R0.eval 0 := by
        rw [hR0, eval_prod]
        refine prod_pos fun r hr => ?_
        obtain ⟨hr0, hrs⟩ := mem_erase.1 hr
        have := lt_of_le_of_ne (hs0 r hrs) hr0
        simpa using this
      have hHR : ∀ r ∈ R.roots, 0 ≤ (-1 : ℝ) ^ (N R r) * H.eval r := by
        intro r hr
        rw [hRr] at hr
        rcases eq_or_lt_of_le (hs0 r hr) with rfl | hr0
        · have e1 : N R 0 = 0 := by
            rw [NR, card_eq_zero, filter_eq_empty_iff]
            exact fun t ht => not_lt.2 (hs0 t ht)
          have e2 : H.eval 0 = c * ((a + k 0) * R0.eval 0) := by
            rw [hH, hT]
            simp only [eval_mul, eval_add, eval_C, eval_sub, eval_one, eval_X]
            ring
          rw [e1, pow_zero, one_mul, e2]
          exact mul_nonneg hc0.le (mul_nonneg (add_nonneg ha (Nat.cast_nonneg _)) hR0pos.le)
        · have h1 := altG r hr hr0
          rw [hGX, eval_mul, eval_X, pow_succ] at h1
          have e : (-1 : ℝ) ^ N R r * -1 * (r * H.eval r) =
              -r * ((-1) ^ N R r * H.eval r) := by ring
          rw [e] at h1
          exact (pos_of_mul_pos_right h1 (neg_pos.2 hr0).le).le
      have hHl : 0 < H.leadingCoeff := by
        have := hGl
        rwa [hGX, leadingCoeff_mul, leadingCoeff_X, one_mul] at this
      have hHd : H.natDegree ≤ R.natDegree := by
        have := hGdeg
        rw [hGX, natDegree_mul X_ne_zero hH0, natDegree_X] at this
        omega
      obtain ⟨sp, hN⟩ := interleave_of_alternating R H hRm.ne_zero
        (by rw [hRr, hRdeg]; rfl) (by rw [hRr]; exact s.nodup) hHl hHd hHR
      refine ⟨by rw [hGX]; exact Splits.X.mul sp, fun x hx hRx hGx => ?_⟩
      rw [hGX, eval_mul, mul_ne_zero_iff] at hGx
      have h1 := hN x hRx hGx.2
      have e : N G x = N H x + 1 := by
        rw [hGX, N, N, roots_mul (mul_ne_zero X_ne_zero hH0), roots_X, Multiset.countP_add,
          add_comm, ← Multiset.cons_zero, Multiset.countP_cons_of_pos _ hx]
        simp
      omega
    · set R1 : ℝ[X] := X * R with hR1
      have hR1ne : R1 ≠ 0 := mul_ne_zero X_ne_zero hRm.ne_zero
      have hR1roots : R1.roots = 0 ::ₘ s.val := by
        rw [hR1, roots_mul hR1ne, roots_X, hRr, Multiset.singleton_add]
      have hR1deg : R1.natDegree = s.card + 1 := by
        rw [hR1, natDegree_mul X_ne_zero hRm.ne_zero, natDegree_X, hRdeg, add_comm]
      have NR1 : ∀ x, N R1 x = N R x + if x < 0 then 1 else 0 := fun x => by
        rw [N, N, hR1roots, hRr, Multiset.countP_cons]
      have hR0pos : 0 < R.eval 0 := by
        rw [hR, eval_prod]
        refine prod_pos fun r hr => ?_
        have := lt_of_le_of_ne (hs0 r hr) (fun e : r = 0 => h0 (e ▸ hr))
        simpa using this
      have halt : ∀ r ∈ R1.roots, 0 ≤ (-1 : ℝ) ^ (N R1 r) * G.eval r := by
        intro r hr
        rw [hR1roots, Multiset.mem_cons] at hr
        rcases hr with rfl | hr
        · have e1 : N R1 0 = 0 := by
            rw [NR1, if_neg (lt_irrefl _), add_zero, NR, card_eq_zero, filter_eq_empty_iff]
            exact fun t ht => not_lt.2 (hs0 t ht)
          have e2 : G.eval 0 = c * (a * R.eval 0) := by
            rw [hG]
            simp only [eval_mul, eval_add, eval_C, eval_sub, eval_one, eval_X]
            ring
          rw [e1, pow_zero, one_mul, e2]
          exact mul_nonneg hc0.le (mul_nonneg ha hR0pos.le)
        · have hr' : r ∈ s := hr
          have hr0 := lt_of_le_of_ne (hs0 r hr') (fun e : r = 0 => h0 (e ▸ hr'))
          rw [NR1, if_pos hr0]
          exact (altG r hr' hr0).le
      obtain ⟨sp, hN⟩ := interleave_of_alternating R1 G hR1ne
        (by rw [hR1roots, hR1deg, Multiset.card_cons]; rfl)
        (by rw [hR1roots, Multiset.nodup_cons]; exact ⟨h0, s.nodup⟩) hGl (by omega) halt
      refine ⟨sp, fun x hx hRx hGx => ?_⟩
      have h1 := hN x (by rw [hR1, eval_mul, eval_X]; exact mul_ne_zero hx.ne hRx) hGx
      rw [NR1, if_pos hx] at h1
      omega
  refine ⟨⟨hZne, hZnn, by rw [hstep]; exact hDs.mul main.1⟩, fun x hx hPx hZx => ?_⟩
  rw [hP, eval_mul, eval_mul] at hPx
  rw [hstep, eval_mul, mul_ne_zero_iff] at hZx
  have hRx : R.eval x ≠ 0 := right_ne_zero_of_mul (right_ne_zero_of_mul hPx)
  have h1 := main.2 x hx hRx hZx.2
  have e1 : N P x = N D x + N R x := by
    conv_lhs => rw [hP]
    rw [N, roots_C_mul _ hc0.ne', ← N, N_mul (mul_ne_zero hDm.ne_zero hRm.ne_zero)]
  have e2 : N (step d a P) x = N D x + N G x := by
    rw [hstep, N_mul (mul_ne_zero hDm.ne_zero hG0)]
  omega

/-- **Lemma 3.1**, first part, zeros counted with multiplicity: `A_a X` has nonnegative
coefficients and only real zeros, and `X ≪ A_a X`. -/
theorem step_real (h : Real0 P) (ha : 0 ≤ a) (hd : (P.natDegree : ℝ) + a ≤ d + 1) :
    Real0 (step d a P) ∧ ∀ x < 0, N P x ≤ N (step d a P) x ∧ N (step d a P) x ≤ N P x + 1 := by
  obtain ⟨g, hN⟩ := step_real_generic h ha hd
  refine ⟨g, fun x hx => ⟨?_, ?_⟩⟩
  · exact N_le_of_generic P _ h.ne g.ne 0 (fun y hy h1 h2 => (hN y hy h1 h2).1) hx
  · exact N_le_of_generic _ P g.ne h.ne 1 (fun y hy h1 h2 => (hN y hy h2 h1).2) hx

/-- **Lemma 3.1**, second part: `A_{a'} X ≪ A_a X` for `a ≤ a'` -/
theorem step_real_mono {a' : ℝ} (h : Real0 P) (ha : 0 ≤ a) (haa : a ≤ a')
    (hd : (P.natDegree : ℝ) + a' ≤ d + 1) {x : ℝ} (hx : x < 0) :
    N (step d a' P) x ≤ N (step d a P) x ∧ N (step d a P) x ≤ N (step d a' P) x + 1 := by
  have hd0 : (P.natDegree : ℝ) + a ≤ d + 1 := by linarith
  obtain ⟨g, hN⟩ := step_real h ha hd0
  obtain ⟨g', hN'⟩ := step_real h (ha.trans haa) hd
  refine ⟨?_, by have := (hN x hx).2; have := (hN' x hx).1; omega⟩
  have main : ∀ y < 0, (step d a' P).eval y ≠ 0 → (step d a P * P).eval y ≠ 0 →
      N (step d a' P) y ≤ N (step d a P) y + 0 := by
    intro y hy h1 h2
    rw [eval_mul, mul_ne_zero_iff] at h2
    have s0 := sign_eval h.splits h.lc_pos h2.2
    have s1 := sign_eval g.splits g.lc_pos h2.1
    have s2 := sign_eval g'.splits g'.lc_pos h1
    have mono : (-1 : ℝ) ^ (N P y) * (step d a P).eval y ≤
        (-1 : ℝ) ^ (N P y) * (step d a' P).eval y := by
      have e : (step d a' P).eval y = (step d a P).eval y + (a' - a) * (1 - y) * P.eval y := by
        rw [eval_step, eval_step]; ring
      have : 0 ≤ (a' - a) * (1 - y) * ((-1 : ℝ) ^ (N P y) * P.eval y) :=
        mul_nonneg (mul_nonneg (by linarith) (by linarith)) s0.le
      rw [e]
      linear_combination this
    have b := hN y hy
    have b' := hN' y hy
    by_contra hc
    have e1 : N (step d a P) y = N P y := by omega
    have e2 : N (step d a' P) y = N P y + 1 := by omega
    rw [e1] at s1
    rw [e2, pow_succ] at s2
    linarith
  obtain ⟨y, hxy, hy0, e6, e2, e3, e4⟩ := exists_right (step d a' P) (step d a P * P) x hx
  have ne : ∀ R : ℝ[X], R ≠ 0 → R.roots.countP (· = y) = 0 → R.eval y ≠ 0 := by
    intro R hR hc he
    exact Multiset.countP_eq_zero.1 hc y ((mem_roots hR).2 he) rfl
  have h1 := main y hy0 (ne _ g'.ne e3) (ne _ (mul_ne_zero g.ne h.ne) e4)
  have e5 : N (step d a P) y = N (step d a P) x := by
    rw [N_mul (mul_ne_zero g.ne h.ne), N_mul (mul_ne_zero g.ne h.ne)] at e2
    have := N_anti (step d a P) hxy.le
    have := N_anti P hxy.le
    omega
  omega

/-! ### The box lemma, interleaving part -/

/-- **Theorem 3.3**, the interleaving statement: a nonnegative combination of the `W_β`, not all
weights zero, has only real zeros and `∑ c_β W_β ≪ W_{β₀}`. -/
theorem box_interleave {ι : Type*} (L n : ℕ) (hL : 1 ≤ L) (b₀ : Multiset ℝ) (B : Finset ι)
    (β : ι → Multiset ℝ) (c : ι → ℝ) (hc : ∀ b ∈ B, 0 ≤ c b) (hpos : ∃ b ∈ B, 0 < c b)
    (h₀ : Adm L n b₀) (hB : ∀ b ∈ B, Adm L n (β b))
    (hlow : ∀ b ∈ B, Dom b₀ (β b)) (hup : ∀ b ∈ B, Dom (β b) (b₀.map (· + 1)))
    (W : ι → ℝ[X]) (hW : ∀ b ∈ B, IsW (β b) (W b)) (W₀ : ℝ[X]) (hW₀ : IsW b₀ W₀) :
    (∑ b ∈ B, C (c b) * W b).Splits ∧
      ∀ x < 0, N (∑ b ∈ B, C (c b) * W b) x ≤ N W₀ x ∧
        N W₀ x ≤ N (∑ b ∈ B, C (c b) * W b) x + 1 := by
  obtain ⟨W₁, hW₁, g₀, gW, hdeg, halt⟩ := box_data L n hL b₀ B β c hc h₀ hB hlow hup W hW
  rw [hW₀.unique hW₁]
  set F := ∑ b ∈ B, C (c b) * W b with hF
  have hFnn : ∀ i, 0 ≤ F.coeff i := fun i => by
    rw [hF, finset_sum_coeff]
    refine sum_nonneg fun b hb => ?_
    rw [coeff_C_mul]
    exact mul_nonneg (hc b hb) ((gW b hb).nonneg i)
  have hF0 : F ≠ 0 := by
    obtain ⟨b, hb, hcb⟩ := hpos
    have : 0 < F.eval 1 := by
      rw [hF, eval_finsetSum]
      refine sum_pos' (fun i hi => ?_) ⟨b, hb, ?_⟩
      · rw [eval_mul, eval_C]
        exact mul_nonneg (hc i hi) ((gW i hi).eval_pos one_pos).le
      · rw [eval_mul, eval_C]
        exact mul_pos hcb ((gW b hb).eval_pos one_pos)
    intro h
    rw [h, eval_zero] at this
    exact lt_irrefl _ this
  have hFl : 0 < F.leadingCoeff :=
    lt_of_le_of_ne (hFnn _) (Ne.symm (leadingCoeff_ne_zero.2 hF0))
  obtain ⟨sp, hN⟩ := interleave_of_alternating W₁ F g₀.ne g₀.card g₀.nodup hFl hdeg halt
  refine ⟨sp, fun x hx => ⟨?_, ?_⟩⟩
  · exact N_le_of_generic F W₁ hF0 g₀.ne 0 (fun y _ h1 h2 => (hN y h2 h1).1) hx
  · exact N_le_of_generic W₁ F g₀.ne hF0 1 (fun y _ h1 h2 => (hN y h1 h2).2) hx

end BoxProof

#print axioms BoxProof.step_series
#print axioms BoxProof.step_real
#print axioms BoxProof.step_real_mono
#print axioms BoxProof.box_interleave
