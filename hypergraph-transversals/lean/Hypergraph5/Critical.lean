import Hypergraph5.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Hall.Basic

/-!
# Critical hypergraphs: Lemmas A, B and C
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- Lemma A: in a critical hypergraph every vertex of an edge lies in a minimum transversal. -/
theorem lemmaA (hc : H.Critical) {e : Finset ℕ} (he : e ∈ H.E) {w : ℕ} (hw : w ∈ e) :
    ∃ T, H.MinT T ∧ w ∈ T := by
  obtain ⟨Q, hQ, hcard⟩ := (H.delE e).exists_minT
  have h : H.IsTransversal (insert w Q) := by
    refine ⟨Finset.insert_subset (H.subset e he hw) hQ.1, fun f hf => ?_⟩
    by_cases hfe : f = e
    · exact ⟨w, Finset.mem_inter.2 ⟨hfe ▸ hw, Finset.mem_insert_self _ _⟩⟩
    · obtain ⟨x, hx⟩ := hQ.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
      rw [Finset.mem_inter] at hx
      exact ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_insert_of_mem hx.2⟩⟩
  refine ⟨insert w Q, ⟨h, ?_⟩, Finset.mem_insert_self _ _⟩
  have h1 := τ_le h
  have h2 := Finset.card_insert_le w Q
  have h3 := hc e he
  omega

/-- keep only the edges lying in `F` -/
def keep (H : Hypergraph) (F : Finset (Finset ℕ)) : Hypergraph where
  V := H.V
  E := H.E.filter (fun e => e ∈ F)
  subset e he := H.subset e (Finset.mem_filter.1 he).1
  uniform e he := H.uniform e (Finset.mem_filter.1 he).1

/-- edges can be deleted, keeping τ, until the hypergraph is critical -/
theorem exists_critical (H : Hypergraph) :
    ∃ K : Hypergraph, K.V = H.V ∧ K.E ⊆ H.E ∧ K.Critical ∧ K.τ = H.τ := by
  have hne : (H.E.powerset.filter (fun F => (H.keep F).τ = H.τ)).Nonempty := by
    refine ⟨H.E, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, ?_⟩⟩
    have : H.keep H.E = H := ext' rfl (Finset.filter_true_of_mem fun _ h => h)
    rw [this]
  obtain ⟨F, hF, hmin⟩ := Finset.exists_min_image _ Finset.card hne
  rw [Finset.mem_filter, Finset.mem_powerset] at hF
  have hKE : (H.keep F).E = F := by
    ext e
    simp only [keep, Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hF.1 h, h⟩⟩
  refine ⟨H.keep F, rfl, Finset.filter_subset _ _, fun e he => ?_, hF.2⟩
  rw [hKE] at he
  refine lt_of_le_of_ne (τ_delE_le _) fun heq => ?_
  have h1 : H.keep (F.erase e) = (H.keep F).delE e := by
    refine ext' rfl ?_
    ext f
    simp only [keep, delE, Finset.mem_filter, Finset.mem_erase]
    tauto
  have h2 := hmin (F.erase e) (Finset.mem_filter.2
    ⟨Finset.mem_powerset.2 ((Finset.erase_subset _ _).trans hF.1), by rw [h1, heq, hF.2]⟩)
  exact absurd h2 (not_le.2 (Finset.card_erase_lt_of_mem he))

/-- the components of a critical hypergraph are critical -/
theorem critical_restrict (hc : H.Critical) {C : Finset ℕ} (hC : C ∈ H.comps) :
    (H.restrict C).Critical := by
  intro e he
  obtain ⟨heH, heC⟩ := mem_restrict_E.1 he
  have hP := H.isPartition_comps
  have hP' : (H.delE e).IsPartition H.comps :=
    ⟨hP.disj, fun D hD => (hP.closed D hD).mono (Finset.erase_subset _ _), hP.cover⟩
  have hlt := hc e heH
  rw [← hP.sum_τ, ← hP'.sum_τ] at hlt
  obtain ⟨D, hD, hDlt⟩ := Finset.exists_lt_of_sum_lt hlt
  have hDC : D = C := by
    by_contra hne
    have : (H.delE e).restrict D = H.restrict D := by
      refine ext' rfl ?_
      ext f
      simp only [mem_restrict_E, delE, Finset.mem_erase]
      constructor
      · rintro ⟨⟨_, h1⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩
        refine ⟨⟨fun hfe => ?_, h1⟩, h2⟩
        obtain ⟨x, hx⟩ := H.edge_nonempty heH
        exact hne (hP.eq_of_mem hD hC (h2 (hfe ▸ hx)) (heC hx))
    rw [this] at hDlt
    exact lt_irrefl _ hDlt
  subst hDC
  have : (H.delE e).restrict D = (H.restrict D).delE e := by
    refine ext' rfl ?_
    ext f
    simp only [mem_restrict_E, delE, Finset.mem_erase]
    tauto
  rwa [this] at hDlt

/-- the set of edges of `H` not in `K` ("constraints") that touch a member of `U` -/
def touching (H K : Hypergraph) (U : Finset (Finset ℕ)) : Finset (Finset ℕ) :=
  (H.E \ K.E).filter (fun f => ∃ C ∈ U, (f ∩ C).Nonempty)

/-- the data of the "setup" for a vertex `v` -/
structure Setup (H : Hypergraph) (v : ℕ) (K : Hypergraph) : Prop where
  V_eq : K.V = H.V.erase v
  E_sub : K.E ⊆ (H.delV v).E
  crit : K.Critical
  tau : K.τ + 1 = H.τ

theorem exists_setup (hc : H.Critical) {v : ℕ} {e : Finset ℕ} (he : e ∈ H.E) (hv : v ∈ e) :
    (H.delV v).τ + 1 = H.τ ∧ ∃ K, H.Setup v K := by
  obtain ⟨Q, hQ, hcard⟩ := (H.delE e).exists_minT
  have hlt := hc e he
  have hle := τ_le_delE he
  have hmiss : ¬ (e ∩ Q).Nonempty := by
    intro h
    have : H.IsTransversal Q := by
      refine ⟨hQ.1, fun f hf => ?_⟩
      by_cases hfe : f = e
      · exact hfe ▸ h
      · exact hQ.2 f (Finset.mem_erase.2 ⟨hfe, hf⟩)
    have := τ_le this
    omega
  have hvQ : v ∉ Q := fun h => hmiss ⟨v, Finset.mem_inter.2 ⟨hv, h⟩⟩
  have hQv : (H.delV v).IsTransversal Q := by
    refine ⟨fun x hx => Finset.mem_erase.2 ⟨fun h => hvQ (h ▸ hx), hQ.1 hx⟩, fun f hf => ?_⟩
    obtain ⟨hf, hvf⟩ := Finset.mem_filter.1 hf
    exact hQ.2 f (Finset.mem_erase.2 ⟨fun h => hvf (by rw [h]; exact hv), hf⟩)
  have h1 := τ_le hQv
  have h2 := τ_le_delV (H.subset e he hv)
  have htau : (H.delV v).τ + 1 = H.τ := by omega
  obtain ⟨K, hKV, hKE, hKc, hKt⟩ := (H.delV v).exists_critical
  exact ⟨htau, K, hKV, hKE, hKc, by omega⟩

namespace Setup

variable {v : ℕ} {K : Hypergraph}

theorem E_sub_H (s : H.Setup v K) : K.E ⊆ H.E :=
  s.E_sub.trans (Finset.filter_subset _ _)

theorem not_mem_V (s : H.Setup v K) : v ∉ K.V := by
  rw [s.V_eq]; exact Finset.notMem_erase _ _

/-- (i): no choice of minimum transversals of the components meets every constraint -/
theorem no_choice (s : H.Setup v K) {T : Finset ℕ → Finset ℕ}
    (hT : ∀ C ∈ K.comps, (K.restrict C).MinT (T C))
    (hmeet : ∀ f ∈ H.E \ K.E, (f ∩ K.comps.biUnion T).Nonempty) : False := by
  have hP := K.isPartition_comps
  have htr : H.IsTransversal (K.comps.biUnion T) := by
    have hK := hP.isTransversal_biUnion fun C hC => (hT C hC).1
    refine ⟨fun x hx => ?_, fun f hf => ?_⟩
    · have := hK.1 hx
      rw [s.V_eq] at this
      exact Finset.mem_of_mem_erase this
    · by_cases hfK : f ∈ K.E
      · exact hK.2 f hfK
      · exact hmeet f (Finset.mem_sdiff.2 ⟨hf, hfK⟩)
  have h1 := τ_le htr
  have h2 := hP.card_biUnion_le_τ hT
  have h3 := s.tau
  omega

/-- (ii): every single constraint can be left as the only one possibly unmet -/
theorem choice (s : H.Setup v K) (hc : H.Critical) {f : Finset ℕ} (hf : f ∈ H.E \ K.E) :
    ∃ Q : Finset ℕ, (∀ C ∈ K.comps, (K.restrict C).MinT (Q ∩ C)) ∧
      ∀ g ∈ H.E \ K.E, g ≠ f → ∃ w, w ∈ g ∧ w ∈ Q ∧ w ∈ K.V := by
  obtain ⟨hfH, hfK⟩ := Finset.mem_sdiff.1 hf
  obtain ⟨Q, hQ, hcard⟩ := (H.delE f).exists_minT
  have hlt := hc f hfH
  have htau := s.tau
  have hmiss : ¬ (f ∩ Q).Nonempty := by
    intro h
    have : H.IsTransversal Q := by
      refine ⟨hQ.1, fun g hg => ?_⟩
      by_cases hgf : g = f
      · exact hgf ▸ h
      · exact hQ.2 g (Finset.mem_erase.2 ⟨hgf, hg⟩)
    have := τ_le this
    have := τ_le_delE hfH
    omega
  have hKQ : ∀ e ∈ K.E, (e ∩ Q.erase v).Nonempty := by
    intro e he
    obtain ⟨x, hx⟩ := hQ.2 e (Finset.mem_erase.2 ⟨fun h => hfK (h ▸ he), s.E_sub_H he⟩)
    rw [Finset.mem_inter] at hx
    refine ⟨x, Finset.mem_inter.2 ⟨hx.1, Finset.mem_erase.2 ⟨fun h => ?_, hx.2⟩⟩⟩
    exact s.not_mem_V (h ▸ K.subset e he hx.1)
  have htr : K.IsTransversal (Q.erase v) := by
    refine ⟨fun x hx => ?_, hKQ⟩
    rw [s.V_eq]
    exact Finset.mem_erase.2 ⟨(Finset.mem_erase.1 hx).1, hQ.1 (Finset.mem_erase.1 hx).2⟩
  have hvQ : v ∉ Q := by
    intro h
    have h1 := τ_le htr
    have h2 := Finset.card_erase_add_one h
    omega
  rw [Finset.erase_eq_of_notMem hvQ] at htr
  refine ⟨Q, ?_, fun g hg hgf => ?_⟩
  · have hP := K.isPartition_comps
    have hle : ∀ C ∈ K.comps, (K.restrict C).τ ≤ (Q ∩ C).card :=
      fun C hC => τ_le (hP.isTransversal_inter htr hC)
    have hsum : ∑ C ∈ K.comps, (Q ∩ C).card ≤ ∑ C ∈ K.comps, (K.restrict C).τ := by
      have h1 := hP.sum_card_inter_le Q
      have h2 := hP.sum_τ
      have h3 := τ_le htr
      omega
    intro C hC
    refine ⟨hP.isTransversal_inter htr hC, ?_⟩
    by_contra hne
    have : ∑ C ∈ K.comps, (K.restrict C).τ < ∑ C ∈ K.comps, (Q ∩ C).card :=
      Finset.sum_lt_sum hle ⟨C, hC, lt_of_le_of_ne (hle C hC) (Ne.symm hne)⟩
    omega
  · obtain ⟨hgH, _⟩ := Finset.mem_sdiff.1 hg
    obtain ⟨w, hw⟩ := hQ.2 g (Finset.mem_erase.2 ⟨hgf, hgH⟩)
    rw [Finset.mem_inter] at hw
    exact ⟨w, hw.1, hw.2, htr.1 hw.2⟩

end Setup

/-- Lemma B -/
theorem lemmaB {v : ℕ} {K : Hypergraph} (s : H.Setup v K) (hcon : H.Connected) (hc : H.Critical)
    {U : Finset (Finset ℕ)} (hU : U ⊆ K.comps) (hbig : ∀ C ∈ U, K.Big C) (hne : U.Nonempty) :
    U.card + 1 ≤ (H.touching K U).card := by
  by_contra hbad
  -- choose a minimal bad `U`
  have hbadne : (U.powerset.filter
      (fun W => W.Nonempty ∧ (H.touching K W).card ≤ W.card)).Nonempty :=
    ⟨U, Finset.mem_filter.2 ⟨Finset.mem_powerset_self _, hne, by omega⟩⟩
  obtain ⟨W, hW, hmin⟩ := Finset.exists_min_image _ Finset.card hbadne
  rw [Finset.mem_filter, Finset.mem_powerset] at hW
  obtain ⟨hWU, hWne, hWbad⟩ := hW
  have hWc : W ⊆ K.comps := hWU.trans hU
  have hsmall : ∀ X ⊆ W, X.Nonempty → X ≠ W → X.card + 1 ≤ (H.touching K X).card := by
    intro X hX hXne hXW
    by_contra h
    have h1 := hmin X (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 (hX.trans hWU), hXne, by omega⟩)
    exact hXW (Finset.eq_of_subset_of_card_le hX h1)
  have hmono : ∀ X ⊆ W, H.touching K X ⊆ H.touching K W := by
    intro X hX f hf
    obtain ⟨hf, C, hC, h⟩ := Finset.mem_filter.1 hf
    exact Finset.mem_filter.2 ⟨hf, C, hX hC, h⟩
  -- the constraints touching `W` form a nonempty set, by connectivity of `H`
  have hNne : (H.touching K W).Nonempty := by
    obtain ⟨C, hC⟩ := hWne
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hcl : H.Closed C := by
      intro f hf
      by_cases hfK : f ∈ K.E
      · exact comp_closed (hWc hC) f hfK
      · refine Or.inr (Finset.disjoint_left.2 fun x hxf hxC => ?_)
        have : f ∈ H.touching K W := Finset.mem_filter.2
          ⟨Finset.mem_sdiff.2 ⟨hf, hfK⟩, C, hC, x, Finset.mem_inter.2 ⟨hxf, hxC⟩⟩
        rw [hempty] at this
        simp at this
    have hCV : C ⊆ H.V := by
      have := comp_subset (hWc hC)
      rw [s.V_eq] at this
      exact this.trans (Finset.erase_subset _ _)
    have h1 := (connected_iff.1 hcon).2 C hCV (comp_nonempty (hWc hC)) hcl
    obtain ⟨e, he⟩ := hbig C (hWU hC)
    -- `v` lies outside `C`
    have hvC : v ∉ C := fun h => s.not_mem_V (comp_subset (hWc hC) h)
    have hvH : v ∈ H.V := by
      by_contra hv
      have hKV : K.V = H.V := by rw [s.V_eq, Finset.erase_eq_of_notMem hv]
      have := s.tau
      have h3 : H.τ ≤ K.τ := by
        obtain ⟨T, hT, hTc⟩ := K.exists_minT
        refine hTc ▸ τ_le ⟨hKV ▸ hT.1, fun f hf => ?_⟩
        by_cases hfK : f ∈ K.E
        · exact hT.2 f hfK
        · exfalso
          have hfC : f ⊆ C := h1.symm ▸ H.subset f hf
          obtain ⟨x, hx⟩ := H.edge_nonempty hf
          have : f ∈ H.touching K W := Finset.mem_filter.2
            ⟨Finset.mem_sdiff.2 ⟨hf, hfK⟩, C, hC, x, Finset.mem_inter.2 ⟨hx, hfC hx⟩⟩
          rw [hempty] at this
          simp at this
      omega
    exact hvC (h1.symm ▸ hvH)
  -- hence `|N(W)| = |W|`
  have hge : W.card ≤ (H.touching K W).card := by
    obtain ⟨C, hC⟩ := hWne
    by_cases h : (W.erase C).Nonempty
    · have h1 := hsmall _ (Finset.erase_subset _ _) h
        (fun h => Finset.notMem_erase C W (h.symm ▸ hC))
      have h2 := Finset.card_le_card (hmono _ (Finset.erase_subset C W))
      have h3 := Finset.card_erase_add_one hC
      omega
    · have h3 := Finset.card_erase_add_one hC
      rw [Finset.not_nonempty_iff_eq_empty] at h
      rw [h, Finset.card_empty] at h3
      have := hNne.card_pos
      omega
  have heq : (H.touching K W).card = W.card := le_antisymm hWbad hge
  -- Hall's theorem: match the members of `W` with the constraints in `N(W)`
  let t : W → Finset (Finset ℕ) := fun C => H.touching K {C.1}
  have hall : ∀ S : Finset W, S.card ≤ (S.biUnion t).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    set X := S.map (Function.Embedding.subtype _) with hX
    have hXW : X ⊆ W := by
      intro C hC
      obtain ⟨D, _, rfl⟩ := Finset.mem_map.1 hC
      exact D.2
    have hXcard : X.card = S.card := Finset.card_map _
    have hbi : S.biUnion t = H.touching K X := by
      ext f
      simp only [Finset.mem_biUnion, t, touching, Finset.mem_filter, Finset.mem_singleton,
        exists_eq_left, hX, Finset.mem_map, Function.Embedding.coe_subtype]
      constructor
      · rintro ⟨C, hC, hf, h⟩; exact ⟨hf, C.1, ⟨C, hC, rfl⟩, h⟩
      · rintro ⟨hf, _, ⟨C, hC, rfl⟩, h⟩; exact ⟨C, hC, hf, h⟩
    rw [hbi, ← hXcard]
    by_cases h : X = W
    · rw [h, heq]
    · have := hsmall X hXW (by rw [hX]; exact hS.map) h
      omega
  obtain ⟨φ, hφinj, hφ⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
  have himg : Finset.univ.image φ = H.touching K W := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 fun C _ => ?_) ?_
    · exact hmono _ (Finset.singleton_subset_iff.2 C.2) (hφ C)
    · rw [Finset.card_image_of_injective _ hφinj, heq, Finset.card_univ, Fintype.card_coe]
  -- a minimum transversal of each component in `W` meeting its matched constraint
  have hmeetC : ∀ C : W, ∃ T, (K.restrict C.1).MinT T ∧ (φ C ∩ T).Nonempty := by
    intro C
    obtain ⟨_, D, hD, w, hw⟩ := Finset.mem_filter.1 (hφ C)
    rw [Finset.mem_singleton] at hD
    subst hD
    rw [Finset.mem_inter] at hw
    obtain ⟨e, he, hwe⟩ := exists_edge_of_big (hWc C.2) (hbig _ (hWU C.2)) hw.2
    obtain ⟨T, hT, hwT⟩ := lemmaA (critical_restrict s.crit (hWc C.2)) he hwe
    exact ⟨T, hT, w, Finset.mem_inter.2 ⟨hw.1, hwT⟩⟩
  choose T hT hTm using hmeetC
  obtain ⟨ℓ, hℓ⟩ := hNne
  obtain ⟨Q, hQ, hQm⟩ := s.choice hc (Finset.mem_filter.1 hℓ).1
  let T' : Finset ℕ → Finset ℕ := fun C => if h : C ∈ W then T ⟨C, h⟩ else Q ∩ C
  refine s.no_choice (T := T') (fun C hC => ?_) (fun g hg => ?_)
  · by_cases h : C ∈ W
    · simp only [T', dif_pos h]; exact hT ⟨C, h⟩
    · simp only [T', dif_neg h]; exact hQ C hC
  · by_cases hgN : g ∈ H.touching K W
    · rw [← himg, Finset.mem_image] at hgN
      obtain ⟨C, _, rfl⟩ := hgN
      obtain ⟨w, hw⟩ := hTm C
      rw [Finset.mem_inter] at hw
      refine ⟨w, Finset.mem_inter.2 ⟨hw.1, Finset.mem_biUnion.2 ⟨C.1, hWc C.2, ?_⟩⟩⟩
      simp only [T', dif_pos C.2]
      exact hw.2
    · have hgℓ : g ≠ ℓ := fun h => hgN (h ▸ hℓ)
      obtain ⟨w, hwg, hwQ, hwK⟩ := hQm g hg hgℓ
      obtain ⟨C, hC, hwC⟩ := K.isPartition_comps.mem_part hwK
      have hCW : C ∉ W := fun h => hgN (Finset.mem_filter.2
        ⟨hg, C, h, w, Finset.mem_inter.2 ⟨hwg, hwC⟩⟩)
      refine ⟨w, Finset.mem_inter.2 ⟨hwg, Finset.mem_biUnion.2 ⟨C, hC, ?_⟩⟩⟩
      simp only [T', dif_neg hCW]
      exact Finset.mem_inter.2 ⟨hwQ, hwC⟩

/-- components without edges contribute nothing to τ or to the edge count -/
theorem sum_big_τ (K : Hypergraph) [DecidablePred K.Big] :
    ∑ C ∈ K.comps.filter K.Big, (K.restrict C).τ = K.τ := by
  rw [← K.isPartition_comps.sum_τ]
  refine Finset.sum_filter_of_ne fun C _ h => ?_
  by_contra hb
  exact h (τ_of_E_empty (Finset.not_nonempty_iff_eq_empty.1 hb))

theorem sum_big_E (K : Hypergraph) [DecidablePred K.Big] :
    ∑ C ∈ K.comps.filter K.Big, (K.restrict C).E.card = K.E.card := by
  rw [← K.isPartition_comps.sum_card_E]
  refine Finset.sum_filter_of_ne fun C _ h => ?_
  exact Finset.card_ne_zero.1 h

/-- Lemma C (Stehlík), for 5-uniform hypergraphs: `m ≥ 2τ − 1`. -/
theorem lemmaC (H : Hypergraph) (hcon : H.Connected) (hc : H.Critical) :
    2 * H.τ ≤ H.E.card + 1 := by
  classical
  induction hn : H.E.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    rcases H.E.eq_empty_or_nonempty with h | ⟨e, he⟩
    · rw [τ_of_E_empty h]; omega
    obtain ⟨v, hv⟩ := H.edge_nonempty he
    obtain ⟨_, K, s⟩ := exists_setup hc he hv
    have heK : e ∉ K.E := fun h => (Finset.mem_filter.1 (s.E_sub h)).2 hv
    have hsplit : (H.E \ K.E).card + K.E.card = H.E.card :=
      Finset.card_sdiff_add_card_eq_card s.E_sub_H
    have hpos : 0 < (H.E \ K.E).card := Finset.card_pos.2 ⟨e, Finset.mem_sdiff.2 ⟨he, heK⟩⟩
    have hcomp : ∀ C ∈ K.comps.filter K.Big,
        2 * (K.restrict C).τ ≤ (K.restrict C).E.card + 1 := by
      intro C hC
      have hC' := (Finset.mem_filter.1 hC).1
      refine ih _ ?_ _ (connected_restrict hC') (critical_restrict s.crit hC') rfl
      have : (K.restrict C).E.card ≤ K.E.card := Finset.card_le_card (Finset.filter_subset _ _)
      omega
    have hp : (K.comps.filter K.Big).card + 1 ≤ (H.E \ K.E).card := by
      rcases (K.comps.filter K.Big).eq_empty_or_nonempty with h | h
      · rw [h, Finset.card_empty]; omega
      · refine (lemmaB s hcon hc (Finset.filter_subset _ _)
          (fun C hC => (Finset.mem_filter.1 hC).2) h).trans
          (Finset.card_le_card (Finset.filter_subset _ _))
    have hsum := Finset.sum_le_sum hcomp
    rw [← Finset.mul_sum, Finset.sum_add_distrib, K.sum_big_τ, K.sum_big_E,
      Finset.sum_const, smul_eq_mul, mul_one] at hsum
    have := s.tau
    omega

end Hypergraph
