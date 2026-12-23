import Hypergraph5.Gadget

/-!
# The induction proving Theorem 1
-/

namespace Hypergraph

variable {H : Hypergraph}

/-! ## degrees -/

theorem sum_deg_eq (H : Hypergraph) (S : Finset ℕ) :
    ∑ x ∈ S, H.deg x = ∑ e ∈ H.E, (S ∩ e).card := by
  simp only [deg, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [← Finset.card_filter, Finset.filter_mem_eq_inter]

/-- double counting of incidences -/
theorem sum_deg (H : Hypergraph) : ∑ x ∈ H.V, H.deg x = 5 * H.E.card := by
  rw [sum_deg_eq, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [Finset.inter_eq_right.2 (H.subset e he), H.uniform e he]

/-! ## the context: a minimal counterexample -/

/-- a minimal counterexample, after Steps 1 and 2 -/
structure Ctx (H : Hypergraph) : Prop where
  conn : H.Connected
  crit : H.Critical
  deg_le : ∀ v ∈ H.V, H.deg v ≤ 3
  IH : ∀ G : Hypergraph, G.V.card + G.E.card < H.V.card + H.E.card → 0 ≤ G.Ψ
  neg : H.Ψ < 0

namespace Ctx

/-- Step 3 -/
theorem step3 (c : H.Ctx) :
    H.E.card + 1 = 2 * H.τ ∧ 5 * H.E.card ≤ 3 * H.V.card ∧
      3 * H.V.card ≤ 5 * H.E.card + 8 := by
  have h1 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 3 := Finset.sum_le_sum c.deg_le
  rw [sum_deg, Finset.sum_const, smul_eq_mul] at h1
  have h2 := lemmaC H c.conn c.crit
  have h3 := c.neg
  simp only [Ψ] at h3
  omega

/-- `D ≤ 8`, in the form: every set of vertices has total degree deficiency at most 8 -/
theorem defect (c : H.Ctx) {S : Finset ℕ} (hS : S ⊆ H.V) :
    3 * S.card ≤ (∑ x ∈ S, H.deg x) + 8 := by
  have h1 : ∑ x ∈ S, (3 - H.deg x) ≤ ∑ x ∈ H.V, (3 - H.deg x) :=
    Finset.sum_le_sum_of_subset hS
  have h2 : ∀ T ⊆ H.V, (∑ x ∈ T, (3 - H.deg x)) + ∑ x ∈ T, H.deg x = 3 * T.card := by
    intro T hT
    rw [← Finset.sum_add_distrib, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => Nat.sub_add_cancel (c.deg_le x (hT hx))
  have h3 := h2 S hS
  have h4 := h2 H.V (Finset.Subset.refl _)
  rw [sum_deg] at h4
  have h5 := c.step3
  omega

/-- Step 4 -/
theorem step4 (c : H.Ctx) : ∃ v ∈ H.V, H.deg v = 3 := by
  by_contra h
  push Not at h
  have h1 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 2 := Finset.sum_le_sum fun x hx => by
    have := c.deg_le x hx
    have := h x hx
    omega
  rw [sum_deg, Finset.sum_const, smul_eq_mul] at h1
  have h2 := c.step3
  have h3 : 1 ≤ H.E.card → 5 ≤ H.V.card := by
    intro h
    obtain ⟨e, he⟩ := Finset.card_pos.1 h
    exact H.uniform e he ▸ Finset.card_le_card (H.subset e he)
  omega

end Ctx

/-! ## Step 5 -/

/-- the conclusion (★) of Step 5 for a vertex `v` -/
structure Star (H : Hypergraph) (v : ℕ) : Prop where
  tau : (H.delV v).τ + 1 = H.τ
  crit : (H.delV v).Critical
  card : (H.delV v).comps.card = 2
  big : ∀ C ∈ (H.delV v).comps, (H.delV v).Big C
  edges : ∀ C ∈ (H.delV v).comps,
    ((H.delV v).restrict C).E.card + 1 = 2 * ((H.delV v).restrict C).τ
  sum : ∑ C ∈ (H.delV v).comps, ((H.delV v).restrict C).Ψ
    = 3 * H.V.card - 5 * H.E.card - 6

theorem card_delV_E (v : ℕ) : (H.delV v).E.card + H.deg v = H.E.card := by
  rw [add_comm]
  exact Finset.card_filter_add_card_filter_not _

theorem sdiff_delV_E (v : ℕ) : H.E \ (H.delV v).E = H.E.filter (fun e => v ∈ e) := by
  ext e
  simp only [delV, Finset.mem_sdiff, Finset.mem_filter]
  tauto

theorem Ctx.star (c : H.Ctx) {v : ℕ} (hv : v ∈ H.V) (hd : H.deg v = 3) : H.Star v := by
  classical
  obtain ⟨e, he⟩ : (H.E.filter (fun e => v ∈ e)).Nonempty := by
    rw [← Finset.card_pos]
    change 0 < H.deg v
    omega
  obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
  obtain ⟨htau, K, s⟩ := exists_setup c.crit he hve
  have h3 := c.step3
  have hn : 5 ≤ H.V.card := H.uniform e he ▸ Finset.card_le_card (H.subset e he)
  have hKV : K.V.card + 1 = H.V.card := by rw [s.V_eq]; exact Finset.card_erase_add_one hv
  have hdel := H.card_delV_E v
  have hKE : K.E.card ≤ (H.delV v).E.card := Finset.card_le_card s.E_sub
  have hP := K.isPartition_comps
  have hnonneg : ∀ C ∈ K.comps, 0 ≤ (K.restrict C).Ψ := by
    intro C hC
    refine c.IH _ ?_
    have h1 : C.card ≤ K.V.card := Finset.card_le_card (comp_subset hC)
    have h2 : (K.restrict C).E.card ≤ K.E.card := Finset.card_le_card (Finset.filter_subset _ _)
    show C.card + (K.restrict C).E.card < H.V.card + H.E.card
    omega
  have hsum := hP.sum_Ψ
  have hΨK : K.Ψ = 3 * H.V.card - 5 * H.E.card - 6
      - 4 * (((H.delV v).E.card : ℤ) - K.E.card) := by
    have := s.tau
    simp only [Ψ]
    omega
  have h0 : 0 ≤ K.Ψ := hsum ▸ Finset.sum_nonneg hnonneg
  have hr : (H.delV v).E.card ≤ K.E.card := by omega
  have hKeq : K = H.delV v :=
    ext' s.V_eq (Finset.eq_of_subset_of_card_le s.E_sub hr)
  have hbig : ∀ C ∈ K.comps, K.Big C := by
    intro C hC
    by_contra hb
    have hE : (K.restrict C).E = ∅ := Finset.not_nonempty_iff_eq_empty.1 hb
    have h1 := Finset.single_le_sum hnonneg hC
    have h2 := (comp_nonempty hC).card_pos
    have h4 : (K.restrict C).Ψ = 3 * C.card := by
      simp [Ψ, τ_of_E_empty hE, hE]
    rw [hsum] at h1
    omega
  have hC : ∀ C ∈ K.comps, 2 * (K.restrict C).τ ≤ (K.restrict C).E.card + 1 :=
    fun C hC => lemmaC _ (connected_restrict hC) (critical_restrict s.crit hC)
  have hbigsum : K.comps.filter K.Big = K.comps := Finset.filter_true_of_mem hbig
  have hsτ := K.sum_big_τ
  have hsE := K.sum_big_E
  rw [hbigsum] at hsτ hsE
  have hpne : K.comps.Nonempty := by
    obtain ⟨x, hx⟩ : K.V.Nonempty := Finset.card_pos.1 (by omega)
    exact ⟨_, compOf_mem_comps hx⟩
  have hB := lemmaB s c.conn c.crit (Finset.Subset.refl _) hbig hpne
  have hN : (H.touching K K.comps).card ≤ (H.E \ K.E).card :=
    Finset.card_le_card (Finset.filter_subset _ _)
  have hsd : (H.E \ K.E).card = 3 := by rw [hKeq, sdiff_delV_E]; exact hd
  have hsumC : ∑ C ∈ K.comps, 2 * (K.restrict C).τ
      ≤ ∑ C ∈ K.comps, ((K.restrict C).E.card + 1) := Finset.sum_le_sum hC
  rw [← Finset.mul_sum, Finset.sum_add_distrib, hsτ, hsE, Finset.sum_const, smul_eq_mul,
    mul_one] at hsumC
  have hKEc : K.E.card + 3 = H.E.card := by rw [hKeq]; omega
  have hp : K.comps.card = 2 := by
    have := s.tau
    omega
  have hedges : ∀ C ∈ K.comps, (K.restrict C).E.card + 1 = 2 * (K.restrict C).τ := by
    intro C hCm
    by_contra hne
    have hlt : ∑ C ∈ K.comps, 2 * (K.restrict C).τ
        < ∑ C ∈ K.comps, ((K.restrict C).E.card + 1) :=
      Finset.sum_lt_sum hC ⟨C, hCm, lt_of_le_of_ne (hC C hCm) (Ne.symm hne)⟩
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hsτ, hsE, Finset.sum_const, smul_eq_mul,
      mul_one] at hlt
    have := s.tau
    omega
  subst hKeq
  refine ⟨htau, s.crit, hp, hbig, hedges, ?_⟩
  rw [hsum, hΨK]
  simp

/-! ## the two components of `H − v` -/

/-- the data: a degree-3 vertex `v` and the two components of `H − v` -/
structure Pair (H : Hypergraph) (v : ℕ) (C₁ C₂ : Finset ℕ) : Prop where
  ctx : H.Ctx
  mem : v ∈ H.V
  deg : H.deg v = 3
  ne : C₁ ≠ C₂
  comps : (H.delV v).comps = {C₁, C₂}

theorem Ctx.exists_pair (c : H.Ctx) {v : ℕ} (hv : v ∈ H.V) (hd : H.deg v = 3)
    {C : Finset ℕ} (hC : C ∈ (H.delV v).comps) : ∃ C', H.Pair v C C' := by
  have h2 := (c.star hv hd).card
  have h1 := Finset.card_erase_add_one hC
  obtain ⟨C', hC'⟩ := Finset.card_eq_one.1 (show ((H.delV v).comps.erase C).card = 1 by omega)
  have hm : C' ∈ (H.delV v).comps.erase C := by rw [hC']; exact Finset.mem_singleton_self _
  refine ⟨C', c, hv, hd, (Finset.ne_of_mem_erase hm).symm, ?_⟩
  rw [← Finset.insert_erase hC, hC']

namespace Pair

variable {v : ℕ} {C₁ C₂ : Finset ℕ}

theorem symm (p : H.Pair v C₁ C₂) : H.Pair v C₂ C₁ :=
  ⟨p.ctx, p.mem, p.deg, p.ne.symm, p.comps.trans (Finset.pair_comm _ _)⟩

theorem star (p : H.Pair v C₁ C₂) : H.Star v := p.ctx.star p.mem p.deg

theorem mem₁ (p : H.Pair v C₁ C₂) : C₁ ∈ (H.delV v).comps := by
  rw [p.comps]; exact Finset.mem_insert_self _ _

theorem mem₂ (p : H.Pair v C₁ C₂) : C₂ ∈ (H.delV v).comps := p.symm.mem₁

theorem sub (p : H.Pair v C₁ C₂) : C₁ ⊆ H.V.erase v := comp_subset p.mem₁

theorem v_notMem (p : H.Pair v C₁ C₂) : v ∉ C₁ :=
  fun h => Finset.notMem_erase v H.V (p.sub h)

theorem disj (p : H.Pair v C₁ C₂) : Disjoint C₁ C₂ :=
  (H.delV v).isPartition_comps.disj p.mem₁ p.mem₂ p.ne

theorem union (p : H.Pair v C₁ C₂) : C₁ ∪ C₂ = H.V.erase v := by
  have := (H.delV v).isPartition_comps.cover
  rwa [p.comps, Finset.biUnion_insert, Finset.singleton_biUnion] at this

/-- `|P ∩ V₁| + |P ∩ V₂| = 4` -/
theorem card_parts (p : H.Pair v C₁ C₂) {e : Finset ℕ} (he : e ∈ H.E) (hv : v ∈ e) :
    (e ∩ C₁).card + (e ∩ C₂).card = 4 := by
  rw [← Finset.card_union_of_disjoint
    (p.disj.mono Finset.inter_subset_right Finset.inter_subset_right),
    ← Finset.inter_union_distrib_left, p.union, Finset.inter_erase,
    Finset.inter_eq_left.2 (H.subset e he), Finset.card_erase_of_mem hv, H.uniform e he]

theorem Ψ_sum (p : H.Pair v C₁ C₂) :
    ((H.delV v).restrict C₁).Ψ + ((H.delV v).restrict C₂).Ψ
      = 3 * H.V.card - 5 * H.E.card - 6 := by
  have := p.star.sum
  rwa [p.comps, Finset.sum_pair p.ne] at this

theorem cover (p : H.Pair v C₁ C₂) :
    ∀ w ∈ C₁, ∃ e ∈ ((H.delV v).restrict C₁).E, w ∈ e :=
  fun _ hw => exists_edge_of_big p.mem₁ (p.star.big _ p.mem₁) hw

theorem five_le (p : H.Pair v C₁ C₂) :
    5 ≤ C₁.card ∧ 1 ≤ ((H.delV v).restrict C₁).E.card := by
  have hb := p.star.big _ p.mem₁
  obtain ⟨e, he⟩ := hb
  refine ⟨?_, Finset.card_pos.2 ⟨e, he⟩⟩
  exact ((H.delV v).restrict C₁).uniform e he ▸
    Finset.card_le_card (((H.delV v).restrict C₁).subset e he)

theorem card_V (p : H.Pair v C₁ C₂) : C₁.card + C₂.card + 1 = H.V.card := by
  rw [← Finset.card_union_of_disjoint p.disj, p.union]
  exact Finset.card_erase_add_one p.mem

theorem card_E (p : H.Pair v C₁ C₂) :
    ((H.delV v).restrict C₁).E.card + ((H.delV v).restrict C₂).E.card + 3 = H.E.card := by
  have h1 := (H.delV v).isPartition_comps.sum_card_E
  rw [p.comps, Finset.sum_pair p.ne] at h1
  have h2 := H.card_delV_E v
  have := p.deg
  omega

/-- the degree in `H` of a vertex of `C₁` splits into its degree in `C₁` and the number of
edges at `v` containing it -/
theorem deg_split (p : H.Pair v C₁ C₂) {x : ℕ} (hx : x ∈ C₁) :
    ((H.delV v).restrict C₁).deg x
      + ((H.E.filter (fun g => v ∈ g)).filter (fun g => x ∈ g)).card = H.deg x := by
  have h : ((H.delV v).restrict C₁).E.filter (fun g => x ∈ g)
      = (H.E.filter (fun g => x ∈ g)).filter (fun g => v ∉ g) := by
    ext g
    rw [Finset.mem_filter, mem_restrict_E]
    simp only [delV, Finset.mem_filter]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, _⟩, h3⟩; exact ⟨⟨h1, h3⟩, h2⟩
    · rintro ⟨⟨h1, h3⟩, h2⟩
      exact ⟨⟨⟨h1, h2⟩, (comp_closed p.mem₁).sub_of_mem
        (Finset.mem_filter.2 ⟨h1, h2⟩) h3 hx⟩, h3⟩
  have h' : (H.E.filter (fun g => v ∈ g)).filter (fun g => x ∈ g)
      = (H.E.filter (fun g => x ∈ g)).filter (fun g => v ∈ g) := by
    rw [Finset.filter_filter, Finset.filter_filter]
    exact Finset.filter_congr fun _ _ => and_comm
  unfold Hypergraph.deg
  rw [h, h', add_comm]
  exact Finset.card_filter_add_card_filter_not _

/-- the gadget lemma applied to the component `C₁` of `H − v` -/
theorem meet_two (p : H.Pair v C₁ C₂) {μ : ℕ} (hμ2 : 2 ≤ μ) (hμ5 : μ ≤ 5)
    (hΨ : ((H.delV v).restrict C₁).Ψ + 5 - 3 * μ < 0) {e f : Finset ℕ}
    (he : μ ≤ (e ∩ C₁).card) (hf : μ ≤ (f ∩ C₁).card) :
    ∃ T, ((H.delV v).restrict C₁).MinT T ∧ (e ∩ T).Nonempty ∧ (f ∩ T).Nonempty := by
  have h5 := p.symm.five_le
  have hV := p.card_V
  have hE := p.card_E
  obtain ⟨T, hT, h1, h2⟩ := gadget (G := (H.delV v).restrict C₁)
    (critical_restrict p.star.crit p.mem₁) p.cover
    (fun G' h => p.ctx.IH G' (by
      change G'.V.card + G'.E.card ≤ C₁.card + ((H.delV v).restrict C₁).E.card + 5 at h
      omega))
    hμ2 hμ5 hΨ (A := e ∩ C₁) (B := f ∩ C₁) Finset.inter_subset_right
    Finset.inter_subset_right he hf
  refine ⟨T, hT, ?_, ?_⟩
  · exact h1.mono fun x hx => by
      simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.2.1, hx.1⟩
  · exact h2.mono fun x hx => by
      simp only [Finset.mem_inter] at hx ⊢; exact ⟨hx.2.1, hx.1⟩

/-- two parts of size at least 3 are met together -/
theorem meet_three (p : H.Pair v C₁ C₂) {e f : Finset ℕ}
    (he : 3 ≤ (e ∩ C₁).card) (hf : 3 ≤ (f ∩ C₁).card) :
    ∃ T, ((H.delV v).restrict C₁).MinT T ∧ (e ∩ T).Nonempty ∧ (f ∩ T).Nonempty := by
  refine p.meet_two (μ := 3) (by omega) (by omega) ?_ he hf
  have h1 := p.Ψ_sum
  have h2 : 0 ≤ ((H.delV v).restrict C₂).Ψ := by
    refine p.ctx.IH _ ?_
    have := p.card_V
    have := p.card_E
    show C₂.card + ((H.delV v).restrict C₂).E.card < H.V.card + H.E.card
    omega
  have h3 := p.ctx.step3
  omega

/-- a single part is met (Lemma A) -/
theorem meet_one (p : H.Pair v C₁ C₂) {e : Finset ℕ} (he : 1 ≤ (e ∩ C₁).card) :
    ∃ T, ((H.delV v).restrict C₁).MinT T ∧ (e ∩ T).Nonempty := by
  obtain ⟨w, hw⟩ := Finset.card_pos.1 he
  rw [Finset.mem_inter] at hw
  obtain ⟨f, hf, hwf⟩ := p.cover w hw.2
  obtain ⟨T, hT, hwT⟩ := lemmaA (critical_restrict p.star.crit p.mem₁) hf hwf
  exact ⟨T, hT, w, Finset.mem_inter.2 ⟨hw.1, hwT⟩⟩

/-- no choice of minimum transversals of `C₁`, `C₂` meets all three parts -/
theorem no_choice (p : H.Pair v C₁ C₂) {T₁ T₂ : Finset ℕ}
    (h₁ : ((H.delV v).restrict C₁).MinT T₁) (h₂ : ((H.delV v).restrict C₂).MinT T₂)
    (h : ∀ e ∈ H.E, v ∈ e → (e ∩ T₁).Nonempty ∨ (e ∩ T₂).Nonempty) : False := by
  have s : H.Setup v (H.delV v) := ⟨rfl, Finset.Subset.refl _, p.star.crit, p.star.tau⟩
  refine s.no_choice (T := fun C => if C = C₁ then T₁ else T₂) (fun C hC => ?_) (fun f hf => ?_)
  · rw [p.comps, Finset.mem_insert, Finset.mem_singleton] at hC
    rcases hC with rfl | rfl
    · rwa [if_pos rfl]
    · rwa [if_neg p.ne.symm]
  · rw [sdiff_delV_E, Finset.mem_filter] at hf
    rw [p.comps, Finset.biUnion_insert, Finset.singleton_biUnion, if_pos rfl,
      if_neg p.ne.symm, Finset.inter_union_distrib_left]
    rcases h f hf.1 hf.2 with h | h
    · exact h.mono Finset.subset_union_left
    · exact h.mono Finset.subset_union_right

/-- each component is touched by at least two of the three edges at `v` -/
theorem touch_two (p : H.Pair v C₁ C₂) {e : Finset ℕ} (he : e ∈ H.E) (hv : v ∈ e)
    (hmiss : e ∩ C₁ = ∅) {f : Finset ℕ} (hf : f ∈ H.E) (hvf : v ∈ f) (hne : f ≠ e) :
    1 ≤ (f ∩ C₁).card := by
  have s : H.Setup v (H.delV v) := ⟨rfl, Finset.Subset.refl _, p.star.crit, p.star.tau⟩
  have hB := lemmaB s p.ctx.conn p.ctx.crit (U := {C₁})
    (Finset.singleton_subset_iff.2 p.mem₁)
    (fun C hC => Finset.mem_singleton.1 hC ▸ p.star.big _ p.mem₁)
    (Finset.singleton_nonempty _)
  set N := H.touching (H.delV v) {C₁} with hN
  have hsub : N ⊆ (H.E.filter (fun g => v ∈ g)).erase e := by
    intro g hg
    rw [hN, touching, sdiff_delV_E, Finset.mem_filter] at hg
    obtain ⟨hg, C, hC, h⟩ := hg
    rw [Finset.mem_singleton] at hC
    refine Finset.mem_erase.2 ⟨fun hge => ?_, hg⟩
    rw [hC, hge, hmiss] at h
    exact Finset.not_nonempty_empty h
  have hc : ((H.E.filter (fun g => v ∈ g)).erase e).card = 2 := by
    have h1 := Finset.card_erase_add_one
      (show e ∈ H.E.filter (fun g => v ∈ g) from Finset.mem_filter.2 ⟨he, hv⟩)
    have h2 : (H.E.filter (fun g => v ∈ g)).card = 3 := p.deg
    omega
  have heq : N = (H.E.filter (fun g => v ∈ g)).erase e := by
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_singleton] at hB
    omega
  have : f ∈ N := by
    rw [heq]; exact Finset.mem_erase.2 ⟨hne, Finset.mem_filter.2 ⟨hf, hvf⟩⟩
  rw [hN, touching, Finset.mem_filter] at this
  obtain ⟨_, C, hC, h⟩ := this
  rw [Finset.mem_singleton] at hC
  exact Finset.card_pos.2 (hC ▸ h)

/-- the three edges at `v` -/
theorem three_edges (p : H.Pair v C₁ C₂) : ∃ x y z : Finset ℕ,
    x ≠ y ∧ x ≠ z ∧ y ≠ z ∧ H.E.filter (fun g => v ∈ g) = {x, y, z} :=
  Finset.card_eq_three.1 p.deg

end Pair

end Hypergraph
