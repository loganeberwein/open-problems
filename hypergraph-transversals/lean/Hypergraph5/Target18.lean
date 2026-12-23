import Hypergraph5.Target8
import Hypergraph5.Target17

/-!
# Target 18: a second extremal hypergraph `F'`, and minimal violators of `16 τ ≤ 3 (n + m)`
-/

namespace Hypergraph

variable {H : Hypergraph}

/-! ## Part 1: `F'` -/

/-- the edge list of `F'` -/
def F'L : List (List ℕ) :=
  [[0, 1, 2, 3, 4], [0, 1, 2, 5, 6], [0, 1, 7, 8, 9], [2, 3, 7, 8, 9], [3, 4, 5, 6, 7],
    [4, 5, 6, 8, 9]]

/-- `F'`: 10 vertices, 6 edges -/
def F' : Hypergraph where
  V := Finset.range 10
  E := (F'L.map List.toFinset).toFinset
  subset := by decide
  uniform := by decide

theorem F'_uniform : ∀ e ∈ F'.E, e.card = 5 := F'.uniform

theorem F'_cards : F'.V.card = 10 ∧ F'.E.card = 6 := by decide +kernel

theorem F'_regular : ∀ v ∈ F'.V, F'.deg v = 3 := by decide +kernel

theorem F'_cert : T17.Cert F' F'L 3 {0, 2, 4}
    [{5, 7}, {3, 8}, {2, 4}, {0, 4}, {0, 8}, {0, 3}] := by decide +kernel

theorem F'_connected_critical : F'.Connected ∧ F'.Critical ∧ F'.τ = 3 := F'_cert.spec

theorem F'_sharp : 18 * F'.τ = 3 * F'.V.card + 4 * F'.E.card := by
  rw [F'_connected_critical.2.2, F'_cards.1, F'_cards.2]

/-- an isomorphism: a map injective on the vertices carrying vertices to vertices and edges to
edges -/
def Isomorphic (H K : Hypergraph) : Prop :=
  ∃ σ : ℕ → ℕ, Set.InjOn σ H.V ∧ H.V.image σ = K.V ∧ H.E.image (fun e => e.image σ) = K.E

/-- some two edges meet in exactly `k` vertices -/
def HasMeet (H : Hypergraph) (k : ℕ) : Prop := ∃ e ∈ H.E, ∃ f ∈ H.E, e ≠ f ∧ (e ∩ f).card = k

instance (H : Hypergraph) (k : ℕ) : Decidable (H.HasMeet k) := by unfold HasMeet; infer_instance

theorem HasMeet.map {H K : Hypergraph} {k : ℕ} (h : Isomorphic H K) (hm : H.HasMeet k) :
    K.HasMeet k := by
  obtain ⟨σ, hinj, _, hE⟩ := h
  obtain ⟨e, he, f, hf, hne, hk⟩ := hm
  have mem : ∀ g ∈ H.E, g.image σ ∈ K.E := fun g hg => hE ▸ Finset.mem_image_of_mem _ hg
  have sub : ∀ g ∈ H.E, ∀ x ∈ g, x ∈ (H.V : Set ℕ) := fun g hg x hx => H.subset g hg hx
  have back : ∀ a ∈ H.E, ∀ b ∈ H.E, a.image σ = b.image σ → a ⊆ b := by
    intro a ha b hb hab x hx
    obtain ⟨y, hy, hyx⟩ := Finset.mem_image.1 (hab ▸ Finset.mem_image_of_mem σ hx)
    exact hinj (sub b hb y hy) (sub a ha x hx) hyx ▸ hy
  refine ⟨_, mem e he, _, mem f hf, fun heq => hne ?_, ?_⟩
  · exact Finset.Subset.antisymm (back e he f hf heq) (back f hf e he heq.symm)
  · have hi : (e ∩ f).image σ = e.image σ ∩ f.image σ := by
      ext z
      simp only [Finset.mem_image, Finset.mem_inter]
      constructor
      · rintro ⟨x, ⟨h1, h2⟩, rfl⟩
        exact ⟨⟨x, h1, rfl⟩, ⟨x, h2, rfl⟩⟩
      · rintro ⟨⟨x, h1, rfl⟩, ⟨y, h2, hy⟩⟩
        exact ⟨x, ⟨h1, hinj (sub f hf y h2) (sub e he x h1) hy ▸ h2⟩, rfl⟩
    rw [← hi, Finset.card_image_of_injOn, hk]
    exact hinj.mono fun x hx => sub e he x (Finset.mem_inter.1 hx).1

/-- `F'` is not isomorphic to `F`: two of its edges meet in 3 vertices, while no two edges of
`F` do. -/
theorem F'_not_iso_F : ¬ Isomorphic F' F := by
  intro h
  have h1 : F'.HasMeet 3 := by decide +kernel
  have h2 : ¬ F.HasMeet 3 := by decide +kernel
  exact h2 (h1.map h)

/-! ## Part 2: minimal violators -/

theorem τ_restrict_le {P : Finset (Finset ℕ)} (hP : H.IsPartition P) {C : Finset ℕ} (hC : C ∈ P) :
    (H.restrict C).τ ≤ H.τ := by
  rw [← hP.sum_τ]
  exact Finset.single_le_sum (f := fun C => (H.restrict C).τ) (fun _ _ => Nat.zero_le _) hC

/-- `gadgetΦ`, using the induction hypothesis only on hypergraphs with `τ ≤ τ(G) + 1`. -/
theorem gadgetΦ_bounded {G : Hypergraph} (hΦ : G.Φ ≤ 0)
    (IH : ∀ G' : Hypergraph, G'.V.card + G'.E.card ≤ G.V.card + G.E.card + 5 →
      G'.τ ≤ G.τ + 1 → 0 ≤ G'.Φ)
    {μ : ℕ} (hμ : μ ≤ 4) (S : Finset (Finset ℕ)) (hS : ∀ A ∈ S, A ⊆ G.V ∧ A.card = μ)
    (hSc : S.card ≤ μ) : ∃ T, G.MinT T ∧ ∀ A ∈ S, (A ∩ T).Nonempty := by
  by_contra hno
  set X : Finset ℕ := (Finset.range (5 - μ)).map (addLeftEmbedding (G.V.sup id + 1)) with hXdef
  have hXc : X.card = 5 - μ := by rw [hXdef, Finset.card_map, Finset.card_range]
  have hXV : Disjoint G.V X := by
    refine Finset.disjoint_left.2 fun x hx hxX => ?_
    obtain ⟨i, _, hi⟩ := Finset.mem_map.1 hxX
    have : id x ≤ G.V.sup id := Finset.le_sup hx
    simp only [addLeftEmbedding_apply] at hi
    simp only [id] at this
    omega
  let G' : Hypergraph :=
    { V := G.V ∪ X
      E := S.image (fun A => A ∪ X) ∪ G.E
      subset := by
        intro e he
        rcases Finset.mem_union.1 he with he | he
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 he
          exact Finset.union_subset_union_left (hS A hA).1
        · exact (G.subset e he).trans Finset.subset_union_left
      uniform := by
        intro e he
        rcases Finset.mem_union.1 he with he | he
        · obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 he
          rw [Finset.card_union_of_disjoint (hXV.mono_left (hS A hA).1), (hS A hA).2, hXc]
          omega
        · exact G.uniform e he }
  have hVc : G'.V.card = G.V.card + (5 - μ) := by
    show (G.V ∪ X).card = _
    rw [Finset.card_union_of_disjoint hXV, hXc]
  have hEc : G'.E.card ≤ G.E.card + μ := by
    show (S.image (fun A => A ∪ X) ∪ G.E).card ≤ _
    have h1 := Finset.card_union_le (S.image (fun A => A ∪ X)) G.E
    have h2 := Finset.card_image_le (s := S) (f := fun A => A ∪ X)
    omega
  have hτ : G.τ + 1 ≤ G'.τ := by
    refine le_τ fun T hT => ?_
    have htr : G.IsTransversal (T ∩ G.V) := by
      refine ⟨Finset.inter_subset_right, fun e he => ?_⟩
      obtain ⟨x, hx⟩ := hT.2 e (Finset.mem_union_right _ he)
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_inter.2 ⟨hx.2, G.subset e he hx.1⟩⟩⟩
    have h1 := τ_le htr
    by_contra hlt
    have h2 : T ∩ G.V = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    rw [h2] at htr h1
    refine hno ⟨T, ⟨htr, by omega⟩, fun A hA => ?_⟩
    obtain ⟨x, hx⟩ := hT.2 _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hA))
    rw [Finset.mem_inter, Finset.mem_union] at hx
    rcases hx.1 with h | h
    · exact ⟨x, Finset.mem_inter.2 ⟨h, hx.2⟩⟩
    · exact absurd h (Finset.disjoint_left.1 hXV (htr.1 hx.2))
  -- one new vertex meets all the new edges
  have hτ' : G'.τ ≤ G.τ + 1 := by
    obtain ⟨T, hT, hTc⟩ := G.exists_minT
    set x := G.V.sup id + 1 with hx
    have hxX : x ∈ X := Finset.mem_map.2 ⟨0, Finset.mem_range.2 (by omega), by simp [hx]⟩
    have htr : G'.IsTransversal (insert x T) := by
      refine ⟨Finset.insert_subset (Finset.mem_union_right _ hxX)
        (hT.1.trans Finset.subset_union_left), fun e he => ?_⟩
      rcases Finset.mem_union.1 he with he | he
      · obtain ⟨A, _, rfl⟩ := Finset.mem_image.1 he
        exact ⟨x, Finset.mem_inter.2 ⟨Finset.mem_union_right _ hxX, Finset.mem_insert_self _ _⟩⟩
      · obtain ⟨y, hy⟩ := hT.2 e he
        rw [Finset.mem_inter] at hy
        exact ⟨y, Finset.mem_inter.2 ⟨hy.1, Finset.mem_insert_of_mem hy.2⟩⟩
    have h1 := τ_le htr
    have h2 := Finset.card_insert_le x T
    omega
  have h0 := IH G' (by omega) hτ'
  simp only [Φ] at h0 hΦ
  omega

/-- The Section 5 Proposition, with minimality only among violators `G` with `τ(G) ≤ τ(H)`.
The proof is that of `section5`. -/
theorem section5_bounded (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ → G.τ ≤ H.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    H.Connected ∧ H.Critical ∧ H.maxDeg = 4 ∧ H.Φ = -1 ∧ ∀ v ∈ H.V, H.deg v = 4 →
      (H.delV v).Connected ∧ (H.delV v).Critical ∧ (H.delV v).Φ = 0 := by
  have IH : ∀ G : Hypergraph, G.V.card + G.E.card < H.V.card + H.E.card →
      G.τ ≤ H.τ → 0 ≤ G.Φ := by
    intro G hG hGτ
    by_contra h
    have h' : 3 * (G.V.card + G.E.card) < 16 * G.τ := by
      simp only [Φ] at h; omega
    have := hmin G h' hGτ
    omega
  have hneg : H.Φ < 0 := by simp only [Φ]; omega
  -- `H` is connected
  have hcon : H.Connected := by
    have hP := H.isPartition_comps
    rcases Nat.lt_or_ge H.comps.card 2 with h | h
    · unfold Connected
      have : H.comps.card ≠ 0 := by
        intro h0
        rw [Finset.card_eq_zero] at h0
        have := hP.sum_Φ
        rw [h0, Finset.sum_empty] at this
        omega
      omega
    · exfalso
      have : 0 ≤ ∑ C ∈ H.comps, (H.restrict C).Φ := by
        refine Finset.sum_nonneg fun C hC => IH _ ?_ (τ_restrict_le hP hC)
        obtain ⟨D, hD, hne⟩ := Finset.exists_mem_ne (show 1 < H.comps.card by omega) C
        have h1 := Finset.card_le_card
          (Finset.union_subset (hP.part_subset hC) (hP.part_subset hD))
        rw [Finset.card_union_of_disjoint (show Disjoint C D from hP.disj hC hD hne.symm)] at h1
        have h2 := (comp_nonempty hD).card_pos
        have h3 : (H.restrict C).E.card ≤ H.E.card :=
          Finset.card_le_card (Finset.filter_subset _ _)
        show C.card + (H.restrict C).E.card < H.V.card + H.E.card
        omega
      rw [hP.sum_Φ] at this
      omega
  -- `H` is critical
  have hcrit : H.Critical := by
    intro e he
    refine lt_of_le_of_ne (τ_delE_le _) fun heq => ?_
    have h1 : (H.delE e).E.card + 1 = H.E.card := Finset.card_erase_add_one he
    have h2 := IH (H.delE e) (by change H.V.card + _ < _; omega) (τ_delE_le _)
    change 0 ≤ 3 * ((H.V.card : ℤ) + (H.delE e).E.card) - 16 * (H.delE e).τ at h2
    simp only [Φ] at hneg
    omega
  -- the formula for a vertex of positive degree
  have formula : ∀ v ∈ H.V, ∀ K, H.Setup v K →
      H.Φ = K.Φ + 3 * (((H.delV v).E.card : ℤ) - K.E.card) + 3 * H.deg v - 13 ∧ 0 ≤ K.Φ ∧
        K.E.card ≤ (H.delV v).E.card := by
    intro v hv K s
    have hKV : K.V.card + 1 = H.V.card := by rw [s.V_eq]; exact Finset.card_erase_add_one hv
    have hdel := H.card_delV_E v
    have hKE : K.E.card ≤ (H.delV v).E.card := Finset.card_le_card s.E_sub
    have htau := s.tau
    refine ⟨by simp only [Φ]; omega, ?_, hKE⟩
    rw [← K.isPartition_comps.sum_Φ]
    refine Finset.sum_nonneg fun C hC => IH _ ?_
      ((τ_restrict_le K.isPartition_comps hC).trans (by omega))
    have h1 := Finset.card_le_card (comp_subset hC)
    have h2 : (K.restrict C).E.card ≤ K.E.card := Finset.card_le_card (Finset.filter_subset _ _)
    show C.card + (K.restrict C).E.card < H.V.card + H.E.card
    omega
  have hdeg4 : ∀ v ∈ H.V, H.deg v ≤ 4 := by
    intro v hv
    by_contra h
    obtain ⟨e, he⟩ : (H.E.filter (fun e => v ∈ e)).Nonempty := by
      rw [← Finset.card_pos]; change 0 < H.deg v; omega
    obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
    obtain ⟨_, K, s⟩ := exists_setup hcrit he hve
    obtain ⟨h1, h2, h3⟩ := formula v hv K s
    omega
  have hexists : ∃ v ∈ H.V, H.deg v = 4 := by
    by_contra h
    push Not at h
    have h3 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 3 := Finset.sum_le_sum fun x hx => by
      have := hdeg4 x hx
      have := h x hx
      omega
    rw [sum_deg, Finset.sum_const, smul_eq_mul] at h3
    have h1 := H.theorem1
    simp only [Φ] at hneg
    omega
  have hmax : H.maxDeg = 4 := by
    obtain ⟨v, hv, hd⟩ := hexists
    exact le_antisymm (Finset.sup_le hdeg4) (hd ▸ Finset.le_sup hv)
  have main : ∀ v ∈ H.V, H.deg v = 4 → H.Φ = -1 ∧
      (H.delV v).Connected ∧ (H.delV v).Critical ∧ (H.delV v).Φ = 0 := by
    intro v hv hd
    classical
    obtain ⟨e, he⟩ : (H.E.filter (fun e => v ∈ e)).Nonempty := by
      rw [← Finset.card_pos]; change 0 < H.deg v; omega
    obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
    have h5 : 5 ≤ H.V.card := H.uniform e he ▸ Finset.card_le_card (H.subset e he)
    obtain ⟨_, K, s⟩ := exists_setup hcrit he hve
    obtain ⟨hf, hK0, hKE⟩ := formula v hv K s
    have hΦ : H.Φ = -1 := by omega
    have hKΦ : K.Φ = 0 := by omega
    have hKeq : K = H.delV v :=
      ext' s.V_eq (Finset.eq_of_subset_of_card_le s.E_sub (by omega))
    subst hKeq
    set K := H.delV v with hK
    refine ⟨hΦ, ?_, s.crit, hKΦ⟩
    have hP := K.isPartition_comps
    have hsize : ∀ C ∈ K.comps, C.card + (K.restrict C).E.card < H.V.card + H.E.card := by
      intro C hC
      have h1 := Finset.card_le_card (comp_subset hC)
      have h2 : (K.restrict C).E.card ≤ K.E.card := Finset.card_le_card (Finset.filter_subset _ _)
      have h3 : K.V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have h4 := H.card_delV_E v
      rw [← hK] at h4
      omega
    have hnonneg : ∀ C ∈ K.comps, 0 ≤ (K.restrict C).Φ := fun C hC => IH _ (hsize C hC)
      ((τ_restrict_le hP hC).trans (by have := s.tau; omega))
    have hzero : ∀ C ∈ K.comps, (K.restrict C).Φ = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 (hP.sum_Φ.trans hKΦ)
    have hbig : ∀ C ∈ K.comps, K.Big C := by
      intro C hC
      by_contra hb
      have hE : (K.restrict C).E = ∅ := Finset.not_nonempty_iff_eq_empty.1 hb
      have h1 := hzero C hC
      have h2 := (comp_nonempty hC).card_pos
      have h4 : (K.restrict C).Φ = 3 * C.card := by simp [Φ, τ_of_E_empty hE, hE]
      omega
    set E4 := H.E.filter (fun g => v ∈ g) with hE4
    have hE4c : E4.card = 4 := hd
    have hsd : H.E \ K.E = E4 := sdiff_delV_E v
    have htouch : ∀ U ⊆ K.comps, U.Nonempty → Touches E4 U := by
      intro U hU hne
      have := lemmaB s hcon hcrit hU (fun C hC => hbig C (hU hC)) hne
      unfold touching at this
      rwa [hsd] at this
    have hple : K.comps.card ≤ 3 := by
      rcases K.comps.eq_empty_or_nonempty with h | h
      · rw [h]; simp
      have h1 := htouch K.comps (Finset.Subset.refl _) h
      unfold Touches at h1
      have h2 := Finset.card_filter_le E4 (fun e => ∃ C ∈ K.comps, (e ∩ C).Nonempty)
      omega
    have hppos : 0 < K.comps.card := by
      have h3 : K.V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      obtain ⟨x, hx⟩ : K.V.Nonempty := Finset.card_pos.1 (by omega)
      exact Finset.card_pos.2 ⟨_, compOf_mem_comps hx⟩
    -- the parts `P = e \ {v}` are split among the components
    have hparts : ∀ g ∈ E4, ∑ C ∈ K.comps, (g ∩ C).card = 4 := by
      intro g hg
      obtain ⟨hgE, hvg⟩ := Finset.mem_filter.1 hg
      have hd' : (K.comps : Set (Finset ℕ)).PairwiseDisjoint (fun C => g ∩ C) :=
        fun a ha b hb hne => (hP.disj ha hb hne).mono Finset.inter_subset_right
          Finset.inter_subset_right
      have hu : K.comps.biUnion (fun C => g ∩ C) = g.erase v := by
        have : K.comps.biUnion (fun C => g ∩ C) = g ∩ K.comps.biUnion id := by
          ext x
          simp only [Finset.mem_biUnion, Finset.mem_inter, id_eq]
          constructor
          · rintro ⟨C, hC, h1, h2⟩; exact ⟨h1, C, hC, h2⟩
          · rintro ⟨h1, C, hC, h2⟩; exact ⟨C, hC, h1, h2⟩
        rw [this, hP.cover]
        show g ∩ H.V.erase v = g.erase v
        rw [Finset.inter_erase, Finset.inter_eq_left.2 (H.subset g hgE)]
      rw [← Finset.card_biUnion hd', hu, Finset.card_erase_of_mem hvg, H.uniform g hgE]
    let Meets : Finset ℕ → Finset (Finset ℕ) → Prop := fun C S =>
      ∃ T, (K.restrict C).MinT T ∧ ∀ g ∈ S, (g ∩ T).Nonempty
    -- the gadgets, available when there are at least two components
    have hgad : 2 ≤ K.comps.card → ∀ C ∈ K.comps, Gadgets E4 Meets C := by
      intro h2 C hC μ _ hμ3 S _ hSc hSμ
      obtain ⟨D, hD, hne⟩ := Finset.exists_mem_ne (show 1 < K.comps.card by omega) C
      have hDbig : 5 ≤ D.card ∧ 1 ≤ (K.restrict D).E.card := by
        obtain ⟨f, hf⟩ := hbig D hD
        exact ⟨(K.restrict D).uniform f hf ▸ Finset.card_le_card ((K.restrict D).subset f hf),
          Finset.card_pos.2 ⟨f, hf⟩⟩
      have hpair : ({C, D} : Finset (Finset ℕ)) ⊆ K.comps := by
        simp [Finset.insert_subset_iff, hC, hD]
      have hsV : C.card + D.card ≤ K.V.card := by
        rw [← hP.sum_card_V, ← Finset.sum_pair (f := Finset.card) hne.symm]
        exact Finset.sum_le_sum_of_subset hpair
      have hsE : (K.restrict C).E.card + (K.restrict D).E.card ≤ K.E.card := by
        rw [← hP.sum_card_E, ← Finset.sum_pair (f := fun C => (K.restrict C).E.card) hne.symm]
        exact Finset.sum_le_sum_of_subset hpair
      have h3 : K.V.card + 1 = H.V.card := Finset.card_erase_add_one hv
      have h4 := H.card_delV_E v
      rw [← hK] at h4
      have hch : ∀ g ∈ S, ∃ A ⊆ g ∩ C, A.card = μ := fun g hg =>
        Finset.exists_subset_card_eq (hSμ g hg)
      choose! A hAsub hAc using hch
      obtain ⟨T, hT, hmeet⟩ := gadgetΦ_bounded (G := K.restrict C) (le_of_eq (hzero C hC))
        (fun G' hG' hτ' => IH G' (by
            change G'.V.card + G'.E.card ≤ C.card + (K.restrict C).E.card + 5 at hG'
            omega)
          (by have := τ_restrict_le hP hC; have := s.tau; omega))
        (μ := μ) (by omega) (S.image A)
        (fun B hB => by
          obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hB
          exact ⟨(hAsub g hg).trans Finset.inter_subset_right, hAc g hg⟩)
        (Finset.card_image_le.trans hSc)
      refine ⟨T, hT, fun g hg => ?_⟩
      obtain ⟨x, hx⟩ := hmeet (A g) (Finset.mem_image_of_mem _ hg)
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨(Finset.mem_inter.1 (hAsub g hg hx.1)).1, hx.2⟩⟩
    -- contradiction from a suitable choice of minimum transversals
    have finish : ∀ S : Finset ℕ → Finset (Finset ℕ), (∀ C ∈ K.comps, Meets C (S C)) →
        (∀ g ∈ E4, ∃ C ∈ K.comps, g ∈ S C) → False := by
      intro S hS hcov
      have : ∀ C, ∃ T, C ∈ K.comps → (K.restrict C).MinT T ∧ ∀ g ∈ S C, (g ∩ T).Nonempty := by
        intro C
        by_cases hC : C ∈ K.comps
        · obtain ⟨T, hT⟩ := hS C hC
          exact ⟨T, fun _ => hT⟩
        · exact ⟨∅, fun h => absurd h hC⟩
      choose T hT using this
      refine s.no_choice (T := T) (fun C hC => (hT C hC).1) (fun g hg => ?_)
      rw [hsd] at hg
      obtain ⟨C, hC, hgS⟩ := hcov g hg
      obtain ⟨x, hx⟩ := (hT C hC).2 g hgS
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_biUnion.2 ⟨C, hC, hx.2⟩⟩⟩
    unfold Connected
    by_contra hne1
    have h23 : K.comps.card = 2 ∨ K.comps.card = 3 := by omega
    rcases h23 with h2 | h3
    · obtain ⟨C₁, C₂, h12, hc⟩ := Finset.card_eq_two.1 h2
      have m1 : C₁ ∈ K.comps := by rw [hc]; simp
      have m2 : C₂ ∈ K.comps := by rw [hc]; simp
      have htch : ∀ C ∈ K.comps, ∃ g ∈ E4, (g ∩ C).Nonempty := by
        intro C hC
        have h1 := htouch {C} (Finset.singleton_subset_iff.2 hC) (Finset.singleton_nonempty _)
        unfold Touches at h1
        obtain ⟨g, hg⟩ := Finset.card_pos.1 (lt_of_lt_of_le (Nat.succ_pos _) h1)
        obtain ⟨hg, C', hC', h⟩ := Finset.mem_filter.1 hg
        rw [Finset.mem_singleton] at hC'
        exact ⟨g, hg, hC' ▸ h⟩
      obtain ⟨S₁, S₂, a1, a2, hcov⟩ := cases_two (hgad (by omega) _ m1) (hgad (by omega) _ m2)
        hE4c (fun g hg => by
          have := hparts g hg
          rwa [hc, Finset.sum_pair h12] at this)
        (htch _ m1) (htch _ m2)
      refine finish (fun C => if C = C₁ then S₁ else S₂) (fun C hC => ?_) (fun g hg => ?_)
      · rw [hc, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with h | h
        · rw [h, if_pos rfl]; exact a1
        · rw [h, if_neg h12.symm]; exact a2
      · rcases Finset.mem_union.1 (hcov hg) with h | h
        · exact ⟨C₁, m1, by rwa [if_pos rfl]⟩
        · exact ⟨C₂, m2, by rwa [if_neg h12.symm]⟩
    · obtain ⟨C₁, C₂, C₃, h12, h13, h23, hc⟩ := Finset.card_eq_three.1 h3
      have m1 : C₁ ∈ K.comps := by rw [hc]; simp
      have m2 : C₂ ∈ K.comps := by rw [hc]; simp
      have m3 : C₃ ∈ K.comps := by rw [hc]; simp
      obtain ⟨S₁, S₂, S₃, a1, a2, a3, hcov⟩ := cases_three (hgad (by omega) _ m1)
        (hgad (by omega) _ m2) (hgad (by omega) _ m3) hE4c h12 h13 h23
        (fun g hg => by
          have := hparts g hg
          rw [hc, Finset.sum_insert (by simp [h12, h13]), Finset.sum_pair h23] at this
          omega)
        (fun U hU hne => htouch U (hc ▸ hU) hne)
      refine finish (fun C => if C = C₁ then S₁ else if C = C₂ then S₂ else S₃)
        (fun C hC => ?_) (fun g hg => ?_)
      · rw [hc, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hC
        rcases hC with h | h | h
        · rw [h, if_pos rfl]; exact a1
        · rw [h, if_neg h12.symm, if_pos rfl]; exact a2
        · rw [h, if_neg h13.symm, if_neg h23.symm]; exact a3
      · have := hcov hg
        rw [Finset.mem_union, Finset.mem_union] at this
        rcases this with (h | h) | h
        · exact ⟨C₁, m1, by rwa [if_pos rfl]⟩
        · exact ⟨C₂, m2, by rwa [if_neg h12.symm, if_pos rfl]⟩
        · exact ⟨C₃, m3, by rwa [if_neg h13.symm, if_neg h23.symm]⟩
  refine ⟨hcon, hcrit, hmax, ?_, fun v hv hd => (main v hv hd).2⟩
  obtain ⟨v, hv, hd⟩ := hexists
  exact (main v hv hd).1


/-- the bounds for a violator that is minimal among violators with `τ` at most its own -/
theorem violator_bounds (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ → G.τ ≤ H.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    25 ≤ 5 * (H.E.card : ℤ) - 3 * H.V.card ∧ 25 ≤ (H.V.filter fun v => H.deg v = 4).card ∧
      10 ≤ H.τ := by
  obtain ⟨hcon, hcrit, hmax, hΦ, hdel⟩ := section5_bounded H hviol hmin
  have hdeg : ∀ v ∈ H.V, H.deg v ≤ 4 := fun v hv => hmax ▸ Finset.le_sup hv
  obtain ⟨v₀, hv₀, hd₀⟩ : ∃ v ∈ H.V, H.deg v = 4 := by
    have hne : H.V.Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      simp [maxDeg, h] at hmax
    obtain ⟨v, hv, h⟩ := Finset.exists_mem_eq_sup H.V hne H.deg
    exact ⟨v, hv, by rw [← h]; exact hmax⟩
  have hsum := sum_deg H
  have h4n : 5 * H.E.card ≤ 4 * H.V.card := by
    have := Finset.sum_le_sum (g := fun _ => 4) hdeg
    rw [hsum, Finset.sum_const, smul_eq_mul] at this
    omega
  -- facts on `K = H − v` for a vertex `v` of degree 4
  have facts : ∀ v ∈ H.V, H.deg v = 4 →
      (H.delV v).V.card + 1 = H.V.card ∧ (H.delV v).E.card + 4 = H.E.card ∧
      8 * (3 * ((H.delV v).V.card : ℤ) + 4 * (H.delV v).E.card - 18 * (H.delV v).τ)
        = 5 * (H.E.card : ℤ) - 3 * H.V.card - 17 ∧
      18 * (H.delV v).τ ≤ 3 * (H.delV v).V.card + 4 * (H.delV v).E.card := by
    intro v hv hd
    have hV : (H.delV v).V.card + 1 = H.V.card := Finset.card_erase_add_one hv
    have hE : (H.delV v).E.card + 4 = H.E.card := by
      have := H.card_delV_E v
      omega
    have hKΦ := (hdel v hv hd).2.2
    simp only [Φ] at hKΦ
    exact ⟨hV, hE, by omega, theorem1 _⟩
  have h17 : 5 * (H.E.card : ℤ) - 3 * H.V.card ≠ 17 := by
    intro h17
    -- for every vertex `v` of degree 4, `H − v` is 3-regular
    have reg : ∀ v ∈ H.V, H.deg v = 4 → ∀ u ∈ (H.delV v).V, (H.delV v).deg u = 3 := by
      intro v hv hd
      obtain ⟨hV, hE, h8, _⟩ := facts v hv hd
      have hK3 : ∀ u ∈ (H.delV v).V, (H.delV v).deg u ≤ 3 := by
        intro u hu
        by_contra hc
        have h1 := theorem1 ((H.delV v).delV u)
        have h2 := (H.delV v).τ_le_delV hu
        have h3 : ((H.delV v).delV u).V.card + 1 = (H.delV v).V.card := Finset.card_erase_add_one hu
        have h4 := (H.delV v).card_delV_E u
        omega
      have hs := sum_deg (H.delV v)
      have heq : ∑ u ∈ (H.delV v).V, (H.delV v).deg u = ∑ _u ∈ (H.delV v).V, 3 := by
        rw [hs, Finset.sum_const, smul_eq_mul]
        omega
      exact (Finset.sum_eq_sum_iff_of_le hK3).1 heq
    -- so the degree-4 vertices are closed under adjacency
    have closed : H.Closed (H.V.filter fun v => H.deg v = 4) := by
      intro e he
      by_cases hd' : Disjoint e (H.V.filter fun v => H.deg v = 4)
      · exact Or.inr hd'
      refine Or.inl fun u hu => ?_
      obtain ⟨v, hve, hvS⟩ := Finset.not_disjoint_iff.1 hd'
      obtain ⟨hvV, hd⟩ := Finset.mem_filter.1 hvS
      have huV := H.subset e he hu
      refine Finset.mem_filter.2 ⟨huV, ?_⟩
      by_cases huv : u = v
      · rw [huv]; exact hd
      have h3 := reg v hvV hd u (Finset.mem_erase.2 ⟨huv, huV⟩)
      have hlt : (H.delV v).deg u < H.deg u := by
        refine Finset.card_lt_card ⟨Finset.filter_subset_filter _ (Finset.filter_subset _ _), ?_⟩
        intro h
        have := h (Finset.mem_filter.2 ⟨he, hu⟩)
        exact (Finset.mem_filter.1 (Finset.mem_filter.1 this).1).2 hve
      have := hdeg u huV
      omega
    have hall : (H.V.filter fun v => H.deg v = 4) = H.V :=
      (connected_iff.1 hcon).2 _ (Finset.filter_subset _ _)
        ⟨v₀, Finset.mem_filter.2 ⟨hv₀, hd₀⟩⟩ closed
    have h4 : 5 * H.E.card = 4 * H.V.card := by
      have h : ∑ x ∈ H.V, H.deg x = ∑ _x ∈ H.V, 4 := Finset.sum_congr rfl fun x hx => by
        rw [← hall] at hx
        exact (Finset.mem_filter.1 hx).2
      rw [hsum, Finset.sum_const, smul_eq_mul] at h
      omega
    omega
  have h25 : 25 ≤ 5 * (H.E.card : ℤ) - 3 * H.V.card := by
    obtain ⟨_, _, h8, h1⟩ := facts v₀ hv₀ hd₀
    omega
  refine ⟨h25, ?_, ?_⟩
  · have h : ∑ x ∈ H.V, H.deg x ≤ ∑ x ∈ H.V, (3 + if H.deg x = 4 then 1 else 0) :=
      Finset.sum_le_sum fun x hx => by
        have := hdeg x hx
        split <;> omega
    rw [hsum, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, ← Finset.card_filter] at h
    omega
  · simp only [Φ] at hΦ
    omega

/-- **Target 18 (2).** A violator of `16 τ ≤ 3 (n + m)` with `n + m` minimal has
`5 m − 3 n ≥ 25`, at least 25 vertices of degree 4, and `τ ≥ 10`. -/
theorem minimal_violator (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    25 ≤ 5 * (H.E.card : ℤ) - 3 * H.V.card ∧ 25 ≤ (H.V.filter fun v => H.deg v = 4).card ∧
      10 ≤ H.τ :=
  violator_bounds H hviol fun G hG _ => hmin G hG

/-- **Corollary.** Every 5-uniform hypergraph with `τ ≤ 9` satisfies `16 τ ≤ 3 (n + m)`. -/
theorem sixteen_of_τ_le_nine (H : Hypergraph) (hτ : H.τ ≤ 9) :
    16 * H.τ ≤ 3 * (H.V.card + H.E.card) := by
  classical
  by_contra hc
  have hex : ∃ s, ∃ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ ∧ G.τ ≤ 9 ∧
      G.V.card + G.E.card = s := ⟨_, H, by omega, hτ, rfl⟩
  obtain ⟨G, hG, hGτ, hGs⟩ := Nat.find_spec hex
  have h := violator_bounds G hG fun K hK hKτ => by
    rw [hGs]
    exact Nat.find_min' hex ⟨K, hK, hKτ.trans hGτ, rfl⟩
  omega

end Hypergraph
