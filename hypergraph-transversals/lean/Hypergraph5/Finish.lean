import Hypergraph5.Main

/-!
# Step 6, Lemma D and Step 7
-/

namespace Hypergraph

variable {H : Hypergraph}

namespace Pair

variable {v : ℕ} {C₁ C₂ : Finset ℕ}

/-- the case analysis of Step 6, for a labelling `j, k, l` of the three edges at `v` -/
theorem step6_aux (p : H.Pair v C₁ C₂) (h0 : ((H.delV v).restrict C₁).Ψ = 0)
    {j k l : Finset ℕ} (hj : j ∈ H.E ∧ v ∈ j) (hk : k ∈ H.E ∧ v ∈ k)
    (hl : l ∈ H.E ∧ v ∈ l) (hlj : l ≠ j) (hlk : l ≠ k)
    (hall : ∀ e ∈ H.E, v ∈ e → e = j ∨ e = k ∨ e = l) :
    (2 ≤ (j ∩ C₁).card → 2 ≤ (k ∩ C₁).card → False) ∧
      ((j ∩ C₁).card ≤ 1 → (k ∩ C₁).card ≤ 1 → False) := by
  have finish : ∀ T₁ T₂ : Finset ℕ, ((H.delV v).restrict C₁).MinT T₁ →
      ((H.delV v).restrict C₂).MinT T₂ → ((j ∩ T₁).Nonempty ∨ (j ∩ T₂).Nonempty) →
      ((k ∩ T₁).Nonempty ∨ (k ∩ T₂).Nonempty) → ((l ∩ T₁).Nonempty ∨ (l ∩ T₂).Nonempty) →
      False := by
    intro T₁ T₂ h₁ h₂ mj mk ml
    refine p.no_choice h₁ h₂ fun e he hv => ?_
    rcases hall e he hv with rfl | rfl | rfl
    exacts [mj, mk, ml]
  have two : ∀ {e f : Finset ℕ}, 2 ≤ (e ∩ C₁).card → 2 ≤ (f ∩ C₁).card →
      ∃ T, ((H.delV v).restrict C₁).MinT T ∧ (e ∩ T).Nonempty ∧ (f ∩ T).Nonempty :=
    fun he hf => p.meet_two (μ := 2) le_rfl (by omega) (by omega) he hf
  have cj := p.card_parts hj.1 hj.2
  have ck := p.card_parts hk.1 hk.2
  have cl := p.card_parts hl.1 hl.2
  constructor
  · intro aj ak
    rcases Nat.eq_zero_or_pos (l ∩ C₂).card with bl | bl
    · have m : l ∩ C₂ = ∅ := Finset.card_eq_zero.1 bl
      have bj := p.symm.touch_two hl.1 hl.2 m hj.1 hj.2 hlj.symm
      have bk := p.symm.touch_two hl.1 hl.2 m hk.1 hk.2 hlk.symm
      obtain ⟨T₁, h₁, m1, m2⟩ := two (e := l) (f := j) (by omega) aj
      obtain ⟨T₂, h₂, m3⟩ := p.symm.meet_one bk
      exact finish T₁ T₂ h₁ h₂ (Or.inl m2) (Or.inr m3) (Or.inl m1)
    · obtain ⟨T₁, h₁, m1, m2⟩ := two aj ak
      obtain ⟨T₂, h₂, m3⟩ := p.symm.meet_one bl
      exact finish T₁ T₂ h₁ h₂ (Or.inl m1) (Or.inl m2) (Or.inr m3)
  · intro aj ak
    have bj : 3 ≤ (j ∩ C₂).card := by omega
    have bk : 3 ≤ (k ∩ C₂).card := by omega
    rcases Nat.eq_zero_or_pos (l ∩ C₁).card with al | al
    · have m : l ∩ C₁ = ∅ := Finset.card_eq_zero.1 al
      have aj' := p.touch_two hl.1 hl.2 m hj.1 hj.2 hlj.symm
      have ak' := p.touch_two hl.1 hl.2 m hk.1 hk.2 hlk.symm
      obtain ⟨T₂, h₂, m1, m2⟩ := p.symm.meet_three (e := l) (f := k) (by omega) bk
      obtain ⟨T₁, h₁, m3⟩ := p.meet_one aj'
      exact finish T₁ T₂ h₁ h₂ (Or.inl m3) (Or.inr m2) (Or.inr m1)
    · obtain ⟨T₂, h₂, m1, m2⟩ := p.symm.meet_three bj bk
      obtain ⟨T₁, h₁, m3⟩ := p.meet_one al
      exact finish T₁ T₂ h₁ h₂ (Or.inr m1) (Or.inr m2) (Or.inl m3)

/-- Step 6: neither `Ψ(Cᵢ)` is zero.  (Not needed for Lemma D or Step 7.) -/
theorem step6 (p : H.Pair v C₁ C₂) : ((H.delV v).restrict C₁).Ψ ≠ 0 := by
  intro h0
  obtain ⟨x, y, z, hxy, hxz, hyz, h3⟩ := p.three_edges
  have mem : ∀ e, e ∈ H.E ∧ v ∈ e ↔ e = x ∨ e = y ∨ e = z := by
    intro e
    have := Finset.ext_iff.1 h3 e
    simpa only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using this
  have hx := (mem x).2 (Or.inl rfl)
  have hy := (mem y).2 (Or.inr (Or.inl rfl))
  have hz := (mem z).2 (Or.inr (Or.inr rfl))
  have X := p.step6_aux h0 hx hy hz hxz.symm hyz.symm fun e he hv => (mem e).1 ⟨he, hv⟩
  have Y := p.step6_aux h0 hx hz hy hxy.symm hyz fun e he hv => by
    have := (mem e).1 ⟨he, hv⟩; tauto
  have Z := p.step6_aux h0 hy hz hx hxy hxz fun e he hv => by
    have := (mem e).1 ⟨he, hv⟩; tauto
  by_cases ax : 2 ≤ (x ∩ C₁).card <;> by_cases ay : 2 ≤ (y ∩ C₁).card <;>
    by_cases az : 2 ≤ (z ∩ C₁).card
  all_goals first
    | exact X.1 (by omega) (by omega)
    | exact Y.1 (by omega) (by omega)
    | exact Z.1 (by omega) (by omega)
    | exact X.2 (by omega) (by omega)
    | exact Y.2 (by omega) (by omega)
    | exact Z.2 (by omega) (by omega)

/-- the case `U ≠ ∅` of Lemma D, once the edges are labelled so that `b₁ ≤ 2` -/
theorem lemmaD_aux (p : H.Pair v C₁ C₂) {e₁ e₂ e₃ : Finset ℕ}
    (h1 : e₁ ∈ H.E ∧ v ∈ e₁) (h2 : e₂ ∈ H.E ∧ v ∈ e₂) (h3 : e₃ ∈ H.E ∧ v ∈ e₃)
    (h12 : e₁ ≠ e₂)
    (hall : ∀ e ∈ H.E, v ∈ e → e = e₁ ∨ e = e₂ ∨ e = e₃)
    (b2 : 1 ≤ (e₂ ∩ C₂).card) (a3 : (e₃ ∩ C₁).card = 4) (b1 : (e₁ ∩ C₂).card ≤ 2)
    {U : Finset ℕ} (hU : U = C₁.filter (fun x => H.deg x = 3))
    (hU12 : ∀ u ∈ U, u ∈ e₁ ∧ u ∈ e₂) (hU3 : ∀ u ∈ U, u ∉ e₃) : False := by
  have c1 := p.card_parts h1.1 h1.2
  have a1 : 2 ≤ (e₁ ∩ C₁).card := by omega
  have key : ∀ T₁, ((H.delV v).restrict C₁).MinT T₁ → (e₃ ∩ T₁).Nonempty →
      (e₁ ∩ T₁).Nonempty → False := by
    intro T₁ h₁ m3 m1
    obtain ⟨T₂, h₂, m2⟩ := p.symm.meet_one b2
    refine p.no_choice h₁ h₂ fun e he hv => ?_
    rcases hall e he hv with rfl | rfl | rfl
    exacts [Or.inl m1, Or.inr m2, Or.inl m3]
  have a1' : (e₁ ∩ C₁).card = 2 := by
    by_contra h
    obtain ⟨T, hT, m3, m1⟩ := p.meet_three (e := e₃) (f := e₁) (by omega) (by omega)
    exact key T hT m3 m1
  have hdisj : Disjoint (e₃ ∩ C₁) (e₁ ∩ C₁) := by
    refine Finset.disjoint_left.2 fun w hw3 hw1 => ?_
    rw [Finset.mem_inter] at hw3 hw1
    obtain ⟨f, hf, hwf⟩ := p.cover w hw3.2
    obtain ⟨T, hT, hwT⟩ := lemmaA (critical_restrict p.star.crit p.mem₁) hf hwf
    exact key T hT ⟨w, Finset.mem_inter.2 ⟨hw3.1, hwT⟩⟩ ⟨w, Finset.mem_inter.2 ⟨hw1.1, hwT⟩⟩
  have hUsub : U ⊆ e₁ ∩ C₁ := fun u hu => Finset.mem_inter.2
    ⟨(hU12 u hu).1, (Finset.mem_filter.1 (hU ▸ hu)).1⟩
  have hUc : U.card ≤ 2 := a1' ▸ Finset.card_le_card hUsub
  have hsix : 6 ≤ C₁.card := by
    have := Finset.card_le_card (Finset.union_subset
      (Finset.inter_subset_right : e₃ ∩ C₁ ⊆ C₁) (Finset.inter_subset_right : e₁ ∩ C₁ ⊆ C₁))
    rw [Finset.card_union_of_disjoint hdisj] at this
    omega
  set G := (H.delV v).restrict C₁ with hG
  have hm1 : G.E.card ≠ 1 := by
    intro h
    obtain ⟨f, hf⟩ := Finset.card_eq_one.1 h
    have : C₁ ⊆ f := by
      intro w hw
      obtain ⟨g, hg, hwg⟩ := p.cover w hw
      rw [← hG, hf, Finset.mem_singleton] at hg
      exact hg ▸ hwg
    have h5 := G.uniform f (by rw [hf]; exact Finset.mem_singleton_self _)
    have := Finset.card_le_card this
    omega
  have hodd : G.E.card + 1 = 2 * G.τ := p.star.edges _ p.mem₁
  have hmpos : 1 ≤ G.E.card := p.five_le.2
  -- the degree deficiency of `C₁`
  have hdef := p.ctx.defect (S := C₁) (p.sub.trans (Finset.erase_subset _ _))
  have hsumU : ∑ x ∈ C₁, H.deg x ≤ 2 * C₁.card + U.card := by
    have : ∀ x ∈ C₁, H.deg x ≤ 2 + if x ∈ U then 1 else 0 := by
      intro x hx
      have h3' := p.ctx.deg_le x (Finset.mem_of_mem_erase (p.sub hx))
      split_ifs with h
      · omega
      · have : H.deg x ≠ 3 := fun hd => h (hU ▸ Finset.mem_filter.2 ⟨hx, hd⟩)
        omega
    refine (Finset.sum_le_sum this).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.inter_eq_right.2
        (hUsub.trans Finset.inter_subset_right), Nat.cast_id, mul_comm]
  -- degrees inside `C₁`
  have hpt : ∀ x ∈ C₁, G.deg x + ((if x ∈ U then 1 else 0) + (if x ∈ e₃ then 1 else 0)) ≤ 2 := by
    intro x hx
    have hd := p.deg_split hx
    rw [← hG] at hd
    have h3' := p.ctx.deg_le x (Finset.mem_of_mem_erase (p.sub hx))
    by_cases hxU : x ∈ U
    · have h2' : 1 < ((H.E.filter (fun g => v ∈ g)).filter (fun g => x ∈ g)).card :=
        Finset.one_lt_card.2 ⟨e₁, Finset.mem_filter.2 ⟨Finset.mem_filter.2 h1, (hU12 x hxU).1⟩,
          e₂, Finset.mem_filter.2 ⟨Finset.mem_filter.2 h2, (hU12 x hxU).2⟩, h12⟩
      rw [if_pos hxU, if_neg (hU3 x hxU)]
      omega
    · have h2' : H.deg x ≠ 3 := fun hd => hxU (hU ▸ Finset.mem_filter.2 ⟨hx, hd⟩)
      rw [if_neg hxU]
      split_ifs with hx3
      · have : 0 < ((H.E.filter (fun g => v ∈ g)).filter (fun g => x ∈ g)).card :=
          Finset.card_pos.2 ⟨e₃, Finset.mem_filter.2 ⟨Finset.mem_filter.2 h3, hx3⟩⟩
        omega
      · omega
  have hsum := Finset.sum_le_sum hpt
  have h5m : ∑ x ∈ C₁, G.deg x = 5 * G.E.card := G.sum_deg
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h5m, Finset.sum_boole, Finset.sum_boole,
    Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
    Finset.inter_eq_right.2 (hUsub.trans Finset.inter_subset_right), Finset.inter_comm C₁ e₃,
    Finset.sum_const, smul_eq_mul, Nat.cast_id, Nat.cast_id, a3] at hsum
  omega

/-- Lemma D -/
theorem lemmaD (p : H.Pair v C₁ C₂)
    (hmin : ∀ u ∈ C₁, H.deg u = 3 → ∀ Q ∈ (H.delV u).comps, ¬ C₂ ⊆ Q → C₁.card ≤ Q.card) :
    C₁.card = 5 ∧ ∀ x ∈ C₁, H.deg x ≤ 2 := by
  classical
  set U := C₁.filter (fun x => H.deg x = 3) with hU
  obtain ⟨x, y, z, hxy, hxz, hyz, h3⟩ := p.three_edges
  have mem : ∀ e, e ∈ H.E ∧ v ∈ e ↔ e = x ∨ e = y ∨ e = z := by
    intro e
    have := Finset.ext_iff.1 h3 e
    simpa only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] using this
  have hx := (mem x).2 (Or.inl rfl)
  have hy := (mem y).2 (Or.inr (Or.inl rfl))
  have hz := (mem z).2 (Or.inr (Or.inr rfl))
  rcases U.eq_empty_or_nonempty with hUe | ⟨u₀, hu₀⟩
  · -- case `U = ∅`
    have hdeg : ∀ w ∈ C₁, H.deg w ≤ 2 := by
      intro w hw
      have h1 := p.ctx.deg_le w (Finset.mem_of_mem_erase (p.sub hw))
      have h2 : H.deg w ≠ 3 := fun h => by
        have : w ∈ U := Finset.mem_filter.2 ⟨hw, h⟩
        rw [hUe] at this
        exact Finset.notMem_empty _ this
      omega
    refine ⟨?_, hdeg⟩
    have hdef := p.ctx.defect (S := C₁) (p.sub.trans (Finset.erase_subset _ _))
    have h8 : C₁.card ≤ 8 := by
      have := Finset.sum_le_sum hdeg
      rw [Finset.sum_const, smul_eq_mul] at this
      omega
    -- two of the three edges meet `C₁`
    obtain ⟨f, g, hf, hg, hfg, hfc, hgc⟩ : ∃ f g : Finset ℕ, (f ∈ H.E ∧ v ∈ f) ∧
        (g ∈ H.E ∧ v ∈ g) ∧ f ≠ g ∧ 1 ≤ (f ∩ C₁).card ∧ 1 ≤ (g ∩ C₁).card := by
      rcases (x ∩ C₁).eq_empty_or_nonempty with m | m
      · exact ⟨y, z, hy, hz, hyz, p.touch_two hx.1 hx.2 m hy.1 hy.2 hxy.symm,
          p.touch_two hx.1 hx.2 m hz.1 hz.2 hxz.symm⟩
      rcases (y ∩ C₁).eq_empty_or_nonempty with m' | m'
      · exact ⟨x, z, hx, hz, hxz, m.card_pos,
          p.touch_two hy.1 hy.2 m' hz.1 hz.2 hyz.symm⟩
      · exact ⟨x, y, hx, hy, hxy, m.card_pos, m'.card_pos⟩
    set G := (H.delV v).restrict C₁ with hG
    have hpt : ∀ w ∈ C₁,
        G.deg w + ((if w ∈ f then 1 else 0) + (if w ∈ g then 1 else 0)) ≤ 2 := by
      intro w hw
      have hd := p.deg_split hw
      rw [← hG] at hd
      have h2 := hdeg w hw
      have hcount : (if w ∈ f then 1 else 0) + (if w ∈ g then 1 else 0)
          ≤ ((H.E.filter (fun g => v ∈ g)).filter (fun g => w ∈ g)).card := by
        have : ({f, g} : Finset (Finset ℕ)).filter (fun g => w ∈ g)
            ⊆ (H.E.filter (fun g => v ∈ g)).filter (fun g => w ∈ g) := by
          refine Finset.filter_subset_filter _ (Finset.insert_subset (Finset.mem_filter.2 hf)
            (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 hg)))
        refine le_trans (le_of_eq ?_) (Finset.card_le_card this)
        rw [Finset.card_filter, Finset.sum_pair hfg]
      omega
    have hsum := Finset.sum_le_sum hpt
    have h5m : ∑ w ∈ C₁, G.deg w = 5 * G.E.card := G.sum_deg
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, h5m, Finset.sum_boole, Finset.sum_boole,
      Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter, Finset.inter_comm C₁ f,
      Finset.inter_comm C₁ g, Finset.sum_const, smul_eq_mul, Nat.cast_id, Nat.cast_id] at hsum
    have hodd : G.E.card + 1 = 2 * G.τ := p.star.edges _ p.mem₁
    have hmpos : 1 ≤ G.E.card := p.five_le.2
    have hm : G.E.card = 1 := by omega
    obtain ⟨e, he⟩ := Finset.card_eq_one.1 hm
    have : C₁ ⊆ e := by
      intro w hw
      obtain ⟨g, hg, hwg⟩ := p.cover w hw
      rw [← hG, he, Finset.mem_singleton] at hg
      exact hg ▸ hwg
    have h5 := G.uniform e (by rw [he]; exact Finset.mem_singleton_self _)
    have := Finset.card_le_card this
    have := p.five_le.1
    omega
  · -- case `U ≠ ∅`
    exfalso
    obtain ⟨x₀, hx₀⟩ := comp_nonempty p.mem₂
    -- every edge at `v` touching `C₂` contains `u`, and some edge at `v` avoids `u`
    have hU_prop : ∀ u ∈ U, (∀ e ∈ H.E, v ∈ e → (e ∩ C₂).Nonempty → u ∈ e) ∧
        ∃ e ∈ H.E, v ∈ e ∧ u ∉ e := by
      intro u hu
      obtain ⟨huC, hud⟩ := Finset.mem_filter.1 hu
      have huV : u ∈ H.V := Finset.mem_of_mem_erase (p.sub huC)
      have hvu : v ≠ u := fun h => p.v_notMem (h ▸ huC)
      have su := p.ctx.star huV hud
      have huC₂ : u ∉ C₂ := Finset.disjoint_left.1 p.disj huC
      have hC₂V : C₂ ⊆ (H.delV u).V := fun w hw => Finset.mem_erase.2
        ⟨fun h => huC₂ (h ▸ hw), Finset.mem_of_mem_erase (p.symm.sub hw)⟩
      have hper : C₂ ⊆ (H.delV u).compOf x₀ := by
        refine comp_persists (G := H.delV v) p.mem₂ hC₂V (fun e he h => ?_) hx₀
        exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, fun hue => huC₂ (h hue)⟩
      set R := (H.delV u).compOf x₀ with hR
      have hRm : R ∈ (H.delV u).comps := compOf_mem_comps (hC₂V hx₀)
      have hvV : v ∈ (H.delV u).V := Finset.mem_erase.2 ⟨hvu, p.mem⟩
      constructor
      · intro e he hve hm
        by_contra hue
        obtain ⟨Q, hQ, hQR⟩ := Finset.exists_mem_ne (s := (H.delV u).comps)
          (by rw [su.card]; omega) R
        have hdis : Disjoint Q R := (H.delV u).isPartition_comps.disj hQ hRm hQR
        have hQC₂ : ¬ C₂ ⊆ Q := fun h =>
          Finset.disjoint_left.1 hdis (h hx₀) (hper hx₀)
        have hle := hmin u huC hud Q hQ hQC₂
        have hQsub : Q ⊆ insert v (C₁.erase u) := by
          intro w hw
          have hwV := comp_subset hQ hw
          obtain ⟨hwu, hwH⟩ := Finset.mem_erase.1 hwV
          rw [Finset.mem_insert, Finset.mem_erase]
          by_cases hwv : w = v
          · exact Or.inl hwv
          · have : w ∈ C₁ ∪ C₂ := by rw [p.union]; exact Finset.mem_erase.2 ⟨hwv, hwH⟩
            rcases Finset.mem_union.1 this with h | h
            · exact Or.inr ⟨hwu, h⟩
            · exact absurd (hper h) (Finset.disjoint_left.1 hdis hw)
        have hcard : (insert v (C₁.erase u)).card = C₁.card := by
          rw [Finset.card_insert_of_notMem (fun h => p.v_notMem (Finset.mem_of_mem_erase h)),
            Finset.card_erase_add_one huC]
        have hQeq : Q = insert v (C₁.erase u) :=
          Finset.eq_of_subset_of_card_le hQsub (by omega)
        have hvQ : v ∈ Q := hQeq ▸ Finset.mem_insert_self _ _
        have hvR : v ∈ R := by
          obtain ⟨w, hw⟩ := hm
          rw [Finset.mem_inter] at hw
          have he' : e ∈ (H.delV u).E := Finset.mem_filter.2 ⟨he, hue⟩
          exact (comp_closed hRm).sub_of_mem he' hw.1 (hper hw.2) hve
        exact Finset.disjoint_left.1 hdis hvQ hvR
      · have hcomp : (H.delV u).compOf v ∈ (H.delV u).comps := compOf_mem_comps hvV
        obtain ⟨e, he, hve⟩ := exists_edge_of_big hcomp (su.big _ hcomp) (mem_compOf_self hvV)
        obtain ⟨he, _⟩ := mem_restrict_E.1 he
        obtain ⟨he, hue⟩ := Finset.mem_filter.1 he
        exact ⟨e, he, hve, hue⟩
    -- label the edges: `e₃` avoids `u₀`
    obtain ⟨e₃, he₃, hv₃, hu₃⟩ := (hU_prop u₀ hu₀).2
    obtain ⟨e₁, e₂, h12, h13, h23, hE⟩ : ∃ e₁ e₂ : Finset ℕ, e₁ ≠ e₂ ∧ e₁ ≠ e₃ ∧ e₂ ≠ e₃ ∧
        ∀ e, e ∈ H.E ∧ v ∈ e ↔ e = e₁ ∨ e = e₂ ∨ e = e₃ := by
      rcases (mem e₃).1 ⟨he₃, hv₃⟩ with h | h | h <;> subst h
      · exact ⟨y, z, hyz, hxy.symm, hxz.symm, fun e => by rw [mem e]; tauto⟩
      · exact ⟨x, z, hxz, hxy, hyz.symm, fun e => by rw [mem e]; tauto⟩
      · exact ⟨x, y, hxy, hxz, hyz, fun e => by rw [mem e]⟩
    have h1 := (hE e₁).2 (Or.inl rfl)
    have h2 := (hE e₂).2 (Or.inr (Or.inl rfl))
    have m3 : e₃ ∩ C₂ = ∅ := by
      rcases (e₃ ∩ C₂).eq_empty_or_nonempty with h | h
      · exact h
      · exact absurd ((hU_prop u₀ hu₀).1 e₃ he₃ hv₃ h) hu₃
    have b1 := p.symm.touch_two he₃ hv₃ m3 h1.1 h1.2 h13
    have b2 := p.symm.touch_two he₃ hv₃ m3 h2.1 h2.2 h23
    have a3 : (e₃ ∩ C₁).card = 4 := by
      have := p.card_parts he₃ hv₃
      rw [m3, Finset.card_empty] at this
      omega
    have hU12 : ∀ u ∈ U, u ∈ e₁ ∧ u ∈ e₂ := fun u hu =>
      ⟨(hU_prop u hu).1 e₁ h1.1 h1.2 (Finset.card_pos.1 b1),
        (hU_prop u hu).1 e₂ h2.1 h2.2 (Finset.card_pos.1 b2)⟩
    have hU3 : ∀ u ∈ U, u ∉ e₃ := by
      intro u hu hu3
      obtain ⟨e, he, hve, hue⟩ := (hU_prop u hu).2
      rcases (hE e).1 ⟨he, hve⟩ with rfl | rfl | rfl
      exacts [hue (hU12 u hu).1, hue (hU12 u hu).2, hue hu3]
    have hall : ∀ e ∈ H.E, v ∈ e → e = e₁ ∨ e = e₂ ∨ e = e₃ :=
      fun e he hv => (hE e).1 ⟨he, hv⟩
    by_cases hb : 3 ≤ (e₁ ∩ C₂).card ∧ 3 ≤ (e₂ ∩ C₂).card
    · obtain ⟨T₂, h₂, n1, n2⟩ := p.symm.meet_three hb.1 hb.2
      obtain ⟨T₁, h₁, n3⟩ := p.meet_one (e := e₃) (by omega)
      refine p.no_choice h₁ h₂ fun e he hv => ?_
      rcases hall e he hv with rfl | rfl | rfl
      exacts [Or.inr n1, Or.inr n2, Or.inl n3]
    · rcases (show (e₁ ∩ C₂).card ≤ 2 ∨ (e₂ ∩ C₂).card ≤ 2 by omega) with h | h
      · exact p.lemmaD_aux h1 h2 ⟨he₃, hv₃⟩ h12 hall b2 a3 h hU hU12 hU3
      · exact p.lemmaD_aux h2 h1 ⟨he₃, hv₃⟩ h12.symm
          (fun e he hv => by have := hall e he hv; tauto) b1 a3 h hU
          (fun u hu => (hU12 u hu).symm) hU3

end Pair

/-- the pairs (degree-3 vertex, component of `H − v`) -/
noncomputable def pairs (H : Hypergraph) : Finset (ℕ × Finset ℕ) :=
  (H.V.filter (fun v => H.deg v = 3)).biUnion
    (fun v => (H.delV v).comps.image (fun C => (v, C)))

theorem mem_pairs {q : ℕ × Finset ℕ} :
    q ∈ H.pairs ↔ q.1 ∈ H.V ∧ H.deg q.1 = 3 ∧ q.2 ∈ (H.delV q.1).comps := by
  obtain ⟨v, C⟩ := q
  simp only [pairs, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨a, ⟨h1, h2⟩, b, hb, rfl, rfl⟩; exact ⟨h1, h2, hb⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨v, ⟨h1, h2⟩, C, h3, rfl, rfl⟩

/-- Step 7: there is no minimal counterexample -/
theorem Ctx.false (c : H.Ctx) : False := by
  obtain ⟨v₀, hv₀, hd₀⟩ := c.step4
  have hne : H.pairs.Nonempty := by
    obtain ⟨C, hC⟩ : (H.delV v₀).comps.Nonempty :=
      Finset.card_pos.1 (by rw [(c.star hv₀ hd₀).card]; omega)
    exact ⟨(v₀, C), mem_pairs.2 ⟨hv₀, hd₀, hC⟩⟩
  -- the smallest component over all degree-3 vertices is a single edge
  obtain ⟨⟨v, C₁⟩, hq, hqmin⟩ := Finset.exists_min_image H.pairs (fun q => q.2.card) hne
  obtain ⟨hv, hd, hC₁⟩ := mem_pairs.1 hq
  obtain ⟨C₂, p⟩ := c.exists_pair hv hd hC₁
  obtain ⟨h5, hdeg⟩ := p.lemmaD fun u hu hud Q hQ _ =>
    hqmin (u, Q) (mem_pairs.2
      ⟨Finset.mem_of_mem_erase (p.sub hu), hud, hQ⟩)
  have hE₀ : C₁ ∈ H.E := by
    obtain ⟨f, hf⟩ := p.star.big _ p.mem₁
    obtain ⟨hf, hfC⟩ := mem_restrict_E.1 hf
    have : f = C₁ :=
      Finset.eq_of_subset_of_card_le hfC (by rw [h5, (H.delV v).uniform f hf])
    exact this ▸ (Finset.mem_filter.1 hf).1
  obtain ⟨w₀, hw₀⟩ := comp_nonempty p.mem₁
  have hw₀d := hdeg w₀ hw₀
  -- among the components avoiding that edge, take a smallest one
  have hne' : (H.pairs.filter (fun q => w₀ ∉ q.2)).Nonempty :=
    ⟨(v, C₂), Finset.mem_filter.2 ⟨mem_pairs.2 ⟨hv, hd, p.mem₂⟩,
      Finset.disjoint_left.1 p.disj hw₀⟩⟩
  obtain ⟨⟨u, Q⟩, hr, hrmin⟩ := Finset.exists_min_image _ (fun q => q.2.card) hne'
  rw [Finset.mem_filter] at hr
  obtain ⟨hr, hw₀Q⟩ := hr
  obtain ⟨hu, hud, hQ⟩ := mem_pairs.1 hr
  change u ∈ H.V at hu
  change H.deg u = 3 at hud
  change Q ∈ (H.delV u).comps at hQ
  have huC₁ : u ∉ C₁ := fun h => by have := hdeg u h; omega
  have hw₀u : w₀ ∈ (H.delV u).V := Finset.mem_erase.2
    ⟨fun h => huC₁ (h ▸ hw₀), Finset.mem_of_mem_erase (p.sub hw₀)⟩
  set R := (H.delV u).compOf w₀ with hR
  have hRm : R ∈ (H.delV u).comps := compOf_mem_comps hw₀u
  have hRQ : Q ≠ R := fun h => hw₀Q (h ▸ mem_compOf_self hw₀u)
  have p' : H.Pair u Q R := by
    obtain ⟨R', p'⟩ := c.exists_pair hu hud hQ
    have : R ∈ ({Q, R'} : Finset (Finset ℕ)) := p'.comps ▸ hRm
    rw [Finset.mem_insert, Finset.mem_singleton] at this
    rcases this with h | h
    · exact absurd h.symm hRQ
    · exact h ▸ p'
  have hC₁R : C₁ ⊆ R :=
    (closed_compOf (H := H.delV u) w₀).sub_of_mem (Finset.mem_filter.2 ⟨hE₀, huC₁⟩) hw₀
      (mem_compOf_self hw₀u)
  have hmin' : ∀ z ∈ Q, H.deg z = 3 → ∀ Q' ∈ (H.delV z).comps, ¬ R ⊆ Q' → Q.card ≤ Q'.card := by
    intro z hz hzd Q' hQ' hRQ'
    have hzV : z ∈ H.V := Finset.mem_of_mem_erase (p'.sub hz)
    have hzR : z ∉ R := Finset.disjoint_left.1 p'.disj hz
    have hper : R ⊆ (H.delV z).compOf w₀ := by
      refine comp_persists (G := H.delV u) hRm (fun w hw => ?_) (fun e he h => ?_)
        (mem_compOf_self hw₀u)
      · exact Finset.mem_erase.2 ⟨fun h => hzR (h ▸ hw),
          Finset.mem_of_mem_erase (comp_subset hRm hw)⟩
      · exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 he).1, fun hze => hzR (h hze)⟩
    have hw₀Q' : w₀ ∉ Q' := fun h => hRQ' (by rw [comp_eq_compOf hQ' h]; exact hper)
    exact hrmin (z, Q') (Finset.mem_filter.2 ⟨mem_pairs.2 ⟨hzV, hzd, hQ'⟩, hw₀Q'⟩)
  obtain ⟨h5', hdeg'⟩ := p'.lemmaD hmin'
  -- two disjoint edges whose vertices have degree at most 2 give `D ≥ 10`
  have hdis : Disjoint C₁ Q := (p'.disj.symm).mono_left hC₁R
  have hsub : C₁ ∪ Q ⊆ H.V := Finset.union_subset
    (p.sub.trans (Finset.erase_subset _ _)) (p'.sub.trans (Finset.erase_subset _ _))
  have h1 := c.defect hsub
  have h2 : ∑ x ∈ C₁ ∪ Q, H.deg x ≤ ∑ _x ∈ C₁ ∪ Q, 2 := Finset.sum_le_sum fun x hx => by
    rcases Finset.mem_union.1 hx with h | h
    exacts [hdeg x h, hdeg' x h]
  rw [Finset.sum_const, smul_eq_mul] at h2
  rw [Finset.card_union_of_disjoint hdis] at h1 h2
  have e1 : C₁.card = 5 := h5
  have e2 : Q.card = 5 := h5'
  omega

/-- every 5-uniform hypergraph has `Ψ ≥ 0` -/
theorem Ψ_nonneg (H : Hypergraph) : 0 ≤ H.Ψ := by
  induction hs : H.V.card + H.E.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hs
    have IH : ∀ G : Hypergraph, G.V.card + G.E.card < H.V.card + H.E.card → 0 ≤ G.Ψ :=
      fun G h => ih _ h G rfl
    by_contra hneg
    rw [not_le] at hneg
    -- Step 1
    have hdeg : ∀ v ∈ H.V, H.deg v ≤ 3 := by
      intro v hv
      by_contra h4
      have h1 := τ_le_delV hv
      have h2 := H.card_delV_E v
      have h3 : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have h0 := IH (H.delV v) (by omega)
      simp only [Ψ] at h0 hneg
      omega
    -- Step 2: criticality
    have hcrit : H.Critical := by
      intro e he
      refine lt_of_le_of_ne (τ_delE_le e) fun heq => ?_
      have h2 : (H.delE e).E.card + 1 = H.E.card := Finset.card_erase_add_one he
      have h3 : (H.delE e).V.card = H.V.card := rfl
      have h0 := IH (H.delE e) (by omega)
      simp only [Ψ] at h0 hneg
      omega
    -- Step 2: connectivity
    have hVne : H.V.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro h
      have hE : H.E = ∅ := by
        refine Finset.eq_empty_of_forall_notMem fun e he => ?_
        have := H.subset e he
        rw [h, Finset.subset_empty] at this
        exact (H.edge_nonempty he).ne_empty this
      simp [Ψ, h, hE, τ_of_E_empty hE] at hneg
    have hconn : H.Connected := by
      refine connected_iff.2 ⟨hVne, fun S hS hSne hcl => ?_⟩
      by_contra hSV
      have hP := H.isPartition_comps
      have hlt : ∀ C ∈ H.comps, C.card < H.V.card := by
        intro C hC
        refine Finset.card_lt_card (lt_of_le_of_ne (comp_subset hC) fun hCV => hSV ?_)
        rw [← hCV]
        exact comp_minimal hC (hCV.symm ▸ hS) hcl hSne
      have : 0 ≤ H.Ψ := by
        rw [← hP.sum_Ψ]
        refine Finset.sum_nonneg fun C hC => IH _ ?_
        have h1 := hlt C hC
        have h2 : (H.restrict C).E.card ≤ H.E.card := Finset.card_le_card (Finset.filter_subset _ _)
        show C.card + (H.restrict C).E.card < H.V.card + H.E.card
        omega
      omega
    exact Ctx.false ⟨hconn, hcrit, hdeg, IH, hneg⟩

end Hypergraph
