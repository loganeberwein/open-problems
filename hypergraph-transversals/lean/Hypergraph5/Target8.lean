import Hypergraph5.Theorems
import Mathlib.Tactic.FinCases

/-!
# Target 8: the Section 5 Proposition on minimal violators of `16 τ ≤ 3 (n + m)`
-/

namespace Hypergraph

variable {H : Hypergraph}

/-- Φ(H) = 3 (n + m) − 16 τ -/
def Φ (H : Hypergraph) : ℤ := 3 * (H.V.card + H.E.card) - 16 * H.τ

theorem IsPartition.sum_Φ {P : Finset (Finset ℕ)} (hP : H.IsPartition P) :
    ∑ C ∈ P, (H.restrict C).Φ = H.Φ := by
  simp only [Φ, restrict_V, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [← hP.sum_card_V, ← hP.sum_card_E, ← hP.sum_τ]
  push_cast
  rfl

/-- The gadget lemma adapted to Φ: `|S| ≤ μ` sets of size `μ` are met together. -/
theorem gadgetΦ {G : Hypergraph} (hΦ : G.Φ ≤ 0)
    (IH : ∀ G' : Hypergraph, G'.V.card + G'.E.card ≤ G.V.card + G.E.card + 5 → 0 ≤ G'.Φ)
    {μ : ℕ} (hμ : μ ≤ 5) (S : Finset (Finset ℕ)) (hS : ∀ A ∈ S, A ⊆ G.V ∧ A.card = μ)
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
  have h0 := IH G' (by omega)
  simp only [Φ] at h0 hΦ
  omega

/-! ## the case analysis, stated abstractly -/

section Cases

variable (E4 : Finset (Finset ℕ)) (Meets : Finset ℕ → Finset (Finset ℕ) → Prop)

/-- what the gadget lemmas give inside the component `C` -/
def Gadgets (C : Finset ℕ) : Prop :=
  ∀ μ : ℕ, 1 ≤ μ → μ ≤ 3 → ∀ S ⊆ E4, S.card ≤ μ → (∀ e ∈ S, μ ≤ (e ∩ C).card) → Meets C S

variable {E4 Meets}

theorem Gadgets.one {C : Finset ℕ} (g : Gadgets E4 Meets C) {e : Finset ℕ} (he : e ∈ E4)
    (h : 1 ≤ (e ∩ C).card) : Meets C {e} :=
  g 1 le_rfl (by omega) _ (by simpa using he) (by simp) (by simpa using h)

theorem Gadgets.two {C : Finset ℕ} (g : Gadgets E4 Meets C) {e f : Finset ℕ} (he : e ∈ E4)
    (hf : f ∈ E4) (h1 : 2 ≤ (e ∩ C).card) (h2 : 2 ≤ (f ∩ C).card) : Meets C {e, f} :=
  g 2 (by omega) (by omega) _ (by simp [Finset.insert_subset_iff, he, hf])
    Finset.card_le_two (by simp [h1, h2])

/-- two components -/
theorem cases_two {C₁ C₂ : Finset ℕ} (g₁ : Gadgets E4 Meets C₁) (g₂ : Gadgets E4 Meets C₂)
    (hE : E4.card = 4) (hsum : ∀ e ∈ E4, (e ∩ C₁).card + (e ∩ C₂).card = 4)
    (ht₁ : ∃ g ∈ E4, (g ∩ C₁).Nonempty) (ht₂ : ∃ g ∈ E4, (g ∩ C₂).Nonempty) :
    ∃ S₁ S₂, Meets C₁ S₁ ∧ Meets C₂ S₂ ∧ E4 ⊆ S₁ ∪ S₂ := by
  -- one side has at most one part of size at least 2
  have lopsided : ∀ A B : Finset ℕ, Gadgets E4 Meets A → Gadgets E4 Meets B →
      (∀ e ∈ E4, (e ∩ A).card + (e ∩ B).card = 4) → (∃ g ∈ E4, (g ∩ B).Nonempty) →
      (E4.filter (fun e => 2 ≤ (e ∩ B).card)).card ≤ 1 →
      ∃ S₁ S₂, Meets A S₁ ∧ Meets B S₂ ∧ E4 ⊆ S₁ ∪ S₂ := by
    intro A B gA gB hs htB hsmall
    have h3 : 3 ≤ (E4.filter (fun e => ¬ 2 ≤ (e ∩ B).card)).card := by
      have := Finset.card_filter_add_card_filter_not (s := E4) (fun e => 2 ≤ (e ∩ B).card)
      omega
    obtain ⟨S, hS, hSc⟩ := Finset.exists_subset_card_eq h3
    have hSE : S ⊆ E4 := hS.trans (Finset.filter_subset _ _)
    have hS3 : ∀ e ∈ S, 3 ≤ (e ∩ A).card := by
      intro e he
      have h1 := (Finset.mem_filter.1 (hS he)).2
      have h2 := hs e (hSE he)
      omega
    obtain ⟨f, hf⟩ : ∃ f, E4 \ S = {f} := by
      refine Finset.card_eq_one.1 ?_
      rw [Finset.card_sdiff_of_subset hSE]
      omega
    have hfm : f ∈ E4 \ S := hf ▸ Finset.mem_singleton_self f
    obtain ⟨hfE, hfS⟩ := Finset.mem_sdiff.1 hfm
    have hrest : ∀ e ∈ E4, e ∈ S ∨ e = f := by
      intro e he
      by_cases h : e ∈ S
      · exact Or.inl h
      · have : e ∈ E4 \ S := Finset.mem_sdiff.2 ⟨he, h⟩
        rw [hf, Finset.mem_singleton] at this
        exact Or.inr this
    by_cases hfB : (f ∩ B).Nonempty
    · refine ⟨S, {f}, gA 3 (by omega) le_rfl S hSE (by omega) hS3,
        gB.one hfE hfB.card_pos, fun e he => ?_⟩
      rcases hrest e he with h | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ (Finset.mem_singleton.2 h)
    · have hf4 : (f ∩ A).card = 4 := by
        have := hs f hfE
        rw [Finset.not_nonempty_iff_eq_empty] at hfB
        rw [hfB, Finset.card_empty] at this
        omega
      obtain ⟨g, hgE, hgB⟩ := htB
      have hgf : g ≠ f := fun h => hfB (h ▸ hgB)
      have hgS : g ∈ S := (hrest g hgE).resolve_right hgf
      refine ⟨insert f (S.erase g), {g}, gA 3 (by omega) le_rfl _ ?_ ?_ ?_,
        gB.one hgE hgB.card_pos, fun e he => ?_⟩
      · exact Finset.insert_subset hfE ((Finset.erase_subset _ _).trans hSE)
      · have h1 := Finset.card_insert_le f (S.erase g)
        have h2 := Finset.card_erase_add_one hgS
        omega
      · intro e he
        rcases Finset.mem_insert.1 he with h | h
        · rw [h]; omega
        · exact hS3 e (Finset.mem_of_mem_erase h)
      · rw [Finset.mem_union, Finset.mem_insert, Finset.mem_erase, Finset.mem_singleton]
        by_cases heg : e = g
        · exact Or.inr heg
        rcases hrest e he with h | h
        · exact Or.inl (Or.inr ⟨heg, h⟩)
        · exact Or.inl (Or.inl h)
  by_cases h2 : (E4.filter (fun e => 2 ≤ (e ∩ C₂).card)).card ≤ 1
  · exact lopsided C₁ C₂ g₁ g₂ hsum ht₂ h2
  by_cases h1 : (E4.filter (fun e => 2 ≤ (e ∩ C₁).card)).card ≤ 1
  · obtain ⟨S₂, S₁, m2, m1, hc⟩ := lopsided C₂ C₁ g₂ g₁
      (fun e he => by rw [add_comm]; exact hsum e he) ht₁ h1
    exact ⟨S₁, S₂, m1, m2, by rwa [Finset.union_comm]⟩
  -- each side has at least two parts of size at least 2: split two and two
  set L₁ := E4.filter (fun e => 2 ≤ (e ∩ C₁).card) with hL1
  set L₂ := E4.filter (fun e => 2 ≤ (e ∩ C₂).card) with hL2
  have hL1E : L₁ ⊆ E4 := Finset.filter_subset _ _
  have hL2E : L₂ ⊆ E4 := Finset.filter_subset _ _
  have hD : E4 \ L₂ ⊆ L₁ := by
    intro e he
    obtain ⟨heE, heL⟩ := Finset.mem_sdiff.1 he
    refine Finset.mem_filter.2 ⟨heE, ?_⟩
    have h3 : ¬ 2 ≤ (e ∩ C₂).card := fun h => heL (Finset.mem_filter.2 ⟨heE, h⟩)
    have h4 := hsum e heE
    omega
  have hDc : (E4 \ L₂).card ≤ 2 := by
    rw [Finset.card_sdiff_of_subset hL2E]
    omega
  obtain ⟨S, hDS, hSL, hSc⟩ := Finset.exists_subsuperset_card_eq hD hDc
    (show 2 ≤ L₁.card by omega)
  have hSE : S ⊆ E4 := hSL.trans hL1E
  refine ⟨S, E4 \ S, g₁ 2 (by omega) (by omega) S hSE (by omega)
      (fun e he => (Finset.mem_filter.1 (hSL he)).2),
    g₂ 2 (by omega) (by omega) _ Finset.sdiff_subset ?_ ?_, fun e he => ?_⟩
  · rw [Finset.card_sdiff_of_subset hSE]; omega
  · intro e he
    obtain ⟨heE, heS⟩ := Finset.mem_sdiff.1 he
    have : e ∈ L₂ := by
      by_contra h
      exact heS (hDS (Finset.mem_sdiff.2 ⟨heE, h⟩))
    exact (Finset.mem_filter.1 this).2
  · rw [Finset.mem_union, Finset.mem_sdiff]
    by_cases h : e ∈ S
    exacts [Or.inl h, Or.inr ⟨he, h⟩]

/-- the conclusion for three components -/
def Cover3 (E4 : Finset (Finset ℕ)) (Meets : Finset ℕ → Finset (Finset ℕ) → Prop)
    (A B C : Finset ℕ) : Prop :=
  ∃ S₁ S₂ S₃, Meets A S₁ ∧ Meets B S₂ ∧ Meets C S₃ ∧ E4 ⊆ S₁ ∪ S₂ ∪ S₃

theorem Cover3.swap {A B C : Finset ℕ} (h : Cover3 E4 Meets A B C) : Cover3 E4 Meets A C B := by
  obtain ⟨S₁, S₂, S₃, m1, m2, m3, hc⟩ := h
  refine ⟨S₁, S₃, S₂, m1, m3, m2, fun e he => ?_⟩
  have := hc he
  simp only [Finset.mem_union] at this ⊢
  tauto

theorem Cover3.rot {A B C : Finset ℕ} (h : Cover3 E4 Meets A B C) : Cover3 E4 Meets B C A := by
  obtain ⟨S₁, S₂, S₃, m1, m2, m3, hc⟩ := h
  refine ⟨S₂, S₃, S₁, m2, m3, m1, fun e he => ?_⟩
  have := hc he
  simp only [Finset.mem_union] at this ⊢
  tauto

/-- some part lies inside one component: lines (2)–(6), with `c_{kx} ≥ 2` -/
theorem lines {I X Y : Finset ℕ} (gI : Gadgets E4 Meets I) (gX : Gadgets E4 Meets X)
    (gY : Gadgets E4 Meets Y) {l k p q : Finset ℕ} (hl : l ∈ E4) (hk : k ∈ E4) (hp : p ∈ E4)
    (hq : q ∈ E4) (hall : ∀ e ∈ E4, e = l ∨ e = k ∨ e = p ∨ e = q)
    (hli : 4 ≤ (l ∩ I).card) (hkx : 2 ≤ (k ∩ X).card) (hpx : 1 ≤ (p ∩ X).card)
    (hqy : 1 ≤ (q ∩ Y).card) (hsp : (p ∩ I).card + (p ∩ X).card + (p ∩ Y).card = 4)
    (hsq : (q ∩ I).card + (q ∩ X).card + (q ∩ Y).card = 4) : Cover3 E4 Meets I X Y := by
  have done : ∀ S₁ S₂ S₃ : Finset (Finset ℕ), Meets I S₁ → Meets X S₂ → Meets Y S₃ →
      (l ∈ S₁ ∪ S₂ ∪ S₃ ∧ k ∈ S₁ ∪ S₂ ∪ S₃ ∧ p ∈ S₁ ∪ S₂ ∪ S₃ ∧ q ∈ S₁ ∪ S₂ ∪ S₃) →
      Cover3 E4 Meets I X Y := by
    intro S₁ S₂ S₃ m1 m2 m3 h
    refine ⟨S₁, S₂, S₃, m1, m2, m3, fun e he => ?_⟩
    rcases hall e he with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  have hl1 : 1 ≤ (l ∩ I).card := by omega
  have hl2 : 2 ≤ (l ∩ I).card := by omega
  have hk1 : 1 ≤ (k ∩ X).card := by omega
  by_cases h2 : 2 ≤ (p ∩ X).card
  · exact done {l} {k, p} {q} (gI.one hl hl1) (gX.two hk hp hkx h2) (gY.one hq hqy) (by simp)
  by_cases h3 : 2 ≤ (p ∩ I).card
  · exact done {l, p} {k} {q} (gI.two hl hp hl2 h3) (gX.one hk hk1) (gY.one hq hqy) (by simp)
  have hpy : 2 ≤ (p ∩ Y).card := by omega
  have hpy1 : 1 ≤ (p ∩ Y).card := by omega
  by_cases h4 : 2 ≤ (q ∩ Y).card
  · exact done {l} {k} {p, q} (gI.one hl hl1) (gX.one hk hk1) (gY.two hp hq hpy h4) (by simp)
  by_cases h5 : 2 ≤ (q ∩ I).card
  · exact done {l, q} {k} {p} (gI.two hl hq hl2 h5) (gX.one hk hk1) (gY.one hp hpy1) (by simp)
  have hqx : 2 ≤ (q ∩ X).card := by omega
  exact done {l} {k, q} {p} (gI.one hl hl1) (gX.two hk hq hkx hqx) (gY.one hp hpy1) (by simp)

/-- touching condition of Lemma B for a set `U` of components -/
def Touches (E4 : Finset (Finset ℕ)) (U : Finset (Finset ℕ)) : Prop :=
  U.card + 1 ≤ (E4.filter (fun e => ∃ C ∈ U, (e ∩ C).Nonempty)).card

/-- three components, some part lying inside `I` -/
theorem caseA {I X Y : Finset ℕ} (gI : Gadgets E4 Meets I) (gX : Gadgets E4 Meets X)
    (gY : Gadgets E4 Meets Y) (hE : E4.card = 4) (hIX : I ≠ X) (hIY : I ≠ Y) (hXY : X ≠ Y)
    (hsum : ∀ e ∈ E4, (e ∩ I).card + (e ∩ X).card + (e ∩ Y).card = 4)
    (htouch : ∀ U ⊆ ({I, X, Y} : Finset (Finset ℕ)), U.Nonempty → Touches E4 U)
    {l : Finset ℕ} (hl : l ∈ E4) (hli : 4 ≤ (l ∩ I).card) : Cover3 E4 Meets I X Y := by
  let D : Fin 3 → Finset ℕ := ![I, X, Y]
  have hDinj : Function.Injective D := by
    intro a b h
    fin_cases a <;> fin_cases b <;>
      simp_all [D, hIX.symm, hIY.symm, hXY.symm]
  have hDm : ∀ a, D a ∈ ({I, X, Y} : Finset (Finset ℕ)) := by
    intro a; fin_cases a <;> simp [D]
  let t : Fin 3 → Finset (Finset ℕ) := fun a =>
    (E4.erase l).filter (fun e => (e ∩ D a).Nonempty)
  have hallc : ∀ s : Finset (Fin 3), s.card ≤ (s.biUnion t).card := by
    intro s
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simp
    have h1 := htouch (s.image D)
      (Finset.image_subset_iff.2 fun a _ => hDm a) (hs.image D)
    unfold Touches at h1
    rw [Finset.card_image_of_injective _ hDinj] at h1
    have h2 : (E4.filter (fun e => ∃ C ∈ s.image D, (e ∩ C).Nonempty)).erase l ⊆ s.biUnion t := by
      intro e he
      obtain ⟨hel, he⟩ := Finset.mem_erase.1 he
      obtain ⟨heE, C, hC, h⟩ := Finset.mem_filter.1 he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hC
      exact Finset.mem_biUnion.2 ⟨a, ha, Finset.mem_filter.2 ⟨Finset.mem_erase.2 ⟨hel, heE⟩, h⟩⟩
    have h3 := Finset.card_le_card h2
    have h4 := Finset.pred_card_le_card_erase
      (a := l) (s := E4.filter (fun e => ∃ C ∈ s.image D, (e ∩ C).Nonempty))
    omega
  obtain ⟨f, hfinj, hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hallc
  have hfm : ∀ a, f a ∈ E4 ∧ f a ≠ l ∧ (f a ∩ D a).Nonempty := by
    intro a
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 (hf a)
    exact ⟨Finset.mem_of_mem_erase h1, Finset.ne_of_mem_erase h1, h2⟩
  obtain ⟨hk, hkl, hki⟩ := hfm 0
  obtain ⟨hp, hpl, hpx⟩ := hfm 1
  obtain ⟨hq, hql, hqy⟩ := hfm 2
  change (f 0 ∩ I).Nonempty at hki
  change (f 1 ∩ X).Nonempty at hpx
  change (f 2 ∩ Y).Nonempty at hqy
  have hne01 : f 0 ≠ f 1 := fun h => absurd (hfinj h) (by decide)
  have hne02 : f 0 ≠ f 2 := fun h => absurd (hfinj h) (by decide)
  have hne12 : f 1 ≠ f 2 := fun h => absurd (hfinj h) (by decide)
  have hE4 : ({l, f 0, f 1, f 2} : Finset (Finset ℕ)) = E4 := by
    refine Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, hl, hk, hp, hq]) ?_
    rw [hE, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using hne12
    · simp [hne01, hne02]
    · simp [hkl.symm, hpl.symm, hql.symm]
  have hall : ∀ e ∈ E4, e = l ∨ e = f 0 ∨ e = f 1 ∨ e = f 2 := by
    intro e he
    rw [← hE4] at he
    simpa only [Finset.mem_insert, Finset.mem_singleton] using he
  by_cases h1 : 2 ≤ (f 0 ∩ I).card
  · refine ⟨{l, f 0}, {f 1}, {f 2}, gI.two hl hk (by omega) h1, gX.one hp hpx.card_pos,
      gY.one hq hqy.card_pos, fun e he => ?_⟩
    rcases hall e he with h | h | h | h <;> rw [h] <;> simp
  have hk1 := hki.card_pos
  have hk3 := hsum _ hk
  by_cases h2 : 2 ≤ (f 0 ∩ X).card
  · exact lines gI gX gY hl hk hp hq hall hli h2 hpx.card_pos hqy.card_pos (hsum _ hp)
      (hsum _ hq)
  · refine (lines gI gY gX hl hk hq hp (fun e he => ?_) hli (by omega) hqy.card_pos
      hpx.card_pos ?_ ?_).swap
    · rcases hall e he with h | h | h | h
      exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)),
        Or.inr (Or.inr (Or.inl h))]
    · have := hsum _ hq; omega
    · have := hsum _ hp; omega

/-- three components, no part inside one component, `l` and `q` both missing `Y` -/
theorem caseB' {I X Y : Finset ℕ} (gI : Gadgets E4 Meets I) (gX : Gadgets E4 Meets X)
    (gY : Gadgets E4 Meets Y) {j k l q : Finset ℕ} (hj : j ∈ E4) (hk : k ∈ E4) (hl : l ∈ E4)
    (hq : q ∈ E4) (hall : ∀ e ∈ E4, e = j ∨ e = k ∨ e = l ∨ e = q)
    (hji : 2 ≤ (j ∩ I).card) (hki : 2 ≤ (k ∩ I).card)
    (hly : (l ∩ Y).card = 0) (hqy : (q ∩ Y).card = 0)
    (hli3 : (l ∩ I).card ≤ 3) (hqi3 : (q ∩ I).card ≤ 3)
    (hsl : (l ∩ I).card + (l ∩ X).card + (l ∩ Y).card = 4)
    (hsq : (q ∩ I).card + (q ∩ X).card + (q ∩ Y).card = 4)
    (hjy : 1 ≤ (j ∩ Y).card) (hky : 1 ≤ (k ∩ Y).card) : Cover3 E4 Meets I X Y := by
  have done : ∀ S₁ S₂ S₃ : Finset (Finset ℕ), Meets I S₁ → Meets X S₂ → Meets Y S₃ →
      (j ∈ S₁ ∪ S₂ ∪ S₃ ∧ k ∈ S₁ ∪ S₂ ∪ S₃ ∧ l ∈ S₁ ∪ S₂ ∪ S₃ ∧ q ∈ S₁ ∪ S₂ ∪ S₃) →
      Cover3 E4 Meets I X Y := by
    intro S₁ S₂ S₃ m1 m2 m3 h
    refine ⟨S₁, S₂, S₃, m1, m2, m3, fun e he => ?_⟩
    rcases hall e he with rfl | rfl | rfl | rfl
    exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]
  by_cases h1 : 2 ≤ (l ∩ I).card
  · exact done {l, j} {q} {k} (gI.two hl hj h1 hji) (gX.one hq (by omega)) (gY.one hk hky)
      (by simp)
  by_cases h2 : 2 ≤ (q ∩ I).card
  · exact done {q, j} {l} {k} (gI.two hq hj h2 hji) (gX.one hl (by omega)) (gY.one hk hky)
      (by simp)
  exact done {j} {l, q} {k} (gI.one hj (by omega)) (gX.two hl hq (by omega) (by omega))
    (gY.one hk hky) (by simp)

/-- three components, no part inside one component, `I` having two parts of size ≥ 2 -/
theorem caseB {I X Y : Finset ℕ} (gI : Gadgets E4 Meets I) (gX : Gadgets E4 Meets X)
    (gY : Gadgets E4 Meets Y) (hE : E4.card = 4)
    (hsum : ∀ e ∈ E4, (e ∩ I).card + (e ∩ X).card + (e ∩ Y).card = 4)
    (hsmall : ∀ e ∈ E4, (e ∩ I).card ≤ 3)
    (htX : Touches E4 {X}) (htY : Touches E4 {Y})
    (h2 : 2 ≤ (E4.filter (fun e => 2 ≤ (e ∩ I).card)).card) : Cover3 E4 Meets I X Y := by
  obtain ⟨j, hj, k, hk, hjk⟩ := Finset.one_lt_card.1 h2
  obtain ⟨hj, hji⟩ := Finset.mem_filter.1 hj
  obtain ⟨hk, hki⟩ := Finset.mem_filter.1 hk
  have hsub : ({j, k} : Finset (Finset ℕ)) ⊆ E4 := by simp [Finset.insert_subset_iff, hj, hk]
  obtain ⟨l, q, hlq, hR⟩ : ∃ l q, l ≠ q ∧ E4 \ {j, k} = {l, q} := by
    refine Finset.card_eq_two.1 ?_
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hjk, hE]
  have hlm : l ∈ E4 \ {j, k} := by rw [hR]; simp
  have hqm : q ∈ E4 \ {j, k} := by rw [hR]; simp
  have hl := (Finset.mem_sdiff.1 hlm).1
  have hq := (Finset.mem_sdiff.1 hqm).1
  have hall : ∀ e ∈ E4, e = j ∨ e = k ∨ e = l ∨ e = q := by
    intro e he
    by_cases h : e ∈ ({j, k} : Finset (Finset ℕ))
    · rw [Finset.mem_insert, Finset.mem_singleton] at h
      tauto
    · have : e ∈ E4 \ {j, k} := Finset.mem_sdiff.2 ⟨he, h⟩
      rw [hR, Finset.mem_insert, Finset.mem_singleton] at this
      tauto
  have hsl := hsum l hl
  have hsq := hsum q hq
  have hli3 := hsmall l hl
  have hqi3 := hsmall q hq
  -- `l` and `q` can be matched to `X` and `Y`
  have matched : ∀ a b : Finset ℕ, a ∈ E4 → b ∈ E4 → (∀ e ∈ E4, e = j ∨ e = k ∨ e = a ∨ e = b) →
      1 ≤ (a ∩ X).card → 1 ≤ (b ∩ Y).card → Cover3 E4 Meets I X Y := by
    intro a b ha hb hab hax hby
    refine ⟨{j, k}, {a}, {b}, gI.two hj hk hji hki, gX.one ha hax, gY.one hb hby,
      fun e he => ?_⟩
    rcases hab e he with h | h | h | h <;> rw [h] <;> simp
  by_cases m1 : 1 ≤ (l ∩ X).card ∧ 1 ≤ (q ∩ Y).card
  · exact matched l q hl hq hall m1.1 m1.2
  by_cases m2 : 1 ≤ (q ∩ X).card ∧ 1 ≤ (l ∩ Y).card
  · refine matched q l hq hl (fun e he => ?_) m2.1 m2.2
    rcases hall e he with h | h | h | h
    exacts [Or.inl h, Or.inr (Or.inl h), Or.inr (Or.inr (Or.inr h)), Or.inr (Or.inr (Or.inl h))]
  -- otherwise both miss the same component
  have both : ∀ Z : Finset ℕ, Touches E4 {Z} → (l ∩ Z).card = 0 → (q ∩ Z).card = 0 →
      1 ≤ (j ∩ Z).card ∧ 1 ≤ (k ∩ Z).card := by
    intro Z ht hlz hqz
    unfold Touches at ht
    rw [Finset.card_singleton] at ht
    have hsubZ : E4.filter (fun e => ∃ C ∈ ({Z} : Finset (Finset ℕ)), (e ∩ C).Nonempty)
        ⊆ ({j, k} : Finset (Finset ℕ)).filter (fun e => (e ∩ Z).Nonempty) := by
      intro e he
      obtain ⟨heE, C, hC, h⟩ := Finset.mem_filter.1 he
      rw [Finset.mem_singleton] at hC
      rw [hC] at h
      refine Finset.mem_filter.2 ⟨?_, h⟩
      have h' := h.card_pos
      rcases hall e heE with he' | he' | he' | he'
      · simp [he']
      · simp [he']
      · rw [he'] at h'; omega
      · rw [he'] at h'; omega
    have heq : ({j, k} : Finset (Finset ℕ)).filter (fun e => (e ∩ Z).Nonempty) = {j, k} := by
      refine Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) ?_
      have := Finset.card_le_card hsubZ
      rw [Finset.card_pair hjk]
      omega
    have h1 : j ∈ ({j, k} : Finset (Finset ℕ)).filter (fun e => (e ∩ Z).Nonempty) := by
      rw [heq]; simp
    have h2 : k ∈ ({j, k} : Finset (Finset ℕ)).filter (fun e => (e ∩ Z).Nonempty) := by
      rw [heq]; simp
    exact ⟨(Finset.mem_filter.1 h1).2.card_pos, (Finset.mem_filter.1 h2).2.card_pos⟩
  by_cases hly : (l ∩ Y).card = 0
  · have hqy : (q ∩ Y).card = 0 := by omega
    obtain ⟨hjy, hky⟩ := both Y htY hly hqy
    exact caseB' gI gX gY hj hk hl hq hall hji hki hly hqy hli3 hqi3 hsl hsq hjy hky
  · have hlx : (l ∩ X).card = 0 := by omega
    have hqx : (q ∩ X).card = 0 := by omega
    obtain ⟨hjx, hkx⟩ := both X htX hlx hqx
    exact (caseB' gI gY gX hj hk hl hq hall hji hki hlx hqx hli3 hqi3 (by omega) (by omega)
      hjx hkx).swap

/-- three components -/
theorem cases_three {A B C : Finset ℕ} (gA : Gadgets E4 Meets A) (gB : Gadgets E4 Meets B)
    (gC : Gadgets E4 Meets C) (hE : E4.card = 4) (hAB : A ≠ B) (hAC : A ≠ C) (hBC : B ≠ C)
    (hsum : ∀ e ∈ E4, (e ∩ A).card + (e ∩ B).card + (e ∩ C).card = 4)
    (htouch : ∀ U ⊆ ({A, B, C} : Finset (Finset ℕ)), U.Nonempty → Touches E4 U) :
    Cover3 E4 Meets A B C := by
  have hsumB : ∀ e ∈ E4, (e ∩ B).card + (e ∩ C).card + (e ∩ A).card = 4 :=
    fun e he => by have := hsum e he; omega
  have hsumC : ∀ e ∈ E4, (e ∩ C).card + (e ∩ A).card + (e ∩ B).card = 4 :=
    fun e he => by have := hsum e he; omega
  have htB : ∀ U ⊆ ({B, C, A} : Finset (Finset ℕ)), U.Nonempty → Touches E4 U := by
    intro U hU
    refine htouch U (hU.trans fun x hx => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  have htC : ∀ U ⊆ ({C, A, B} : Finset (Finset ℕ)), U.Nonempty → Touches E4 U := by
    intro U hU
    refine htouch U (hU.trans fun x hx => ?_)
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx ⊢; tauto
  by_cases h4 : ∃ l ∈ E4, 4 ≤ (l ∩ A).card ∨ 4 ≤ (l ∩ B).card ∨ 4 ≤ (l ∩ C).card
  · obtain ⟨l, hl, h | h | h⟩ := h4
    · exact caseA gA gB gC hE hAB hAC hBC hsum htouch hl h
    · exact (caseA gB gC gA hE hBC hAB.symm hAC.symm hsumB htB hl h).rot.rot
    · exact (caseA gC gA gB hE hAC.symm hBC.symm hAB hsumC htC hl h).rot
  · push Not at h4
    have t1 : ∀ Z : Finset ℕ, Z = A ∨ Z = B ∨ Z = C → Touches E4 {Z} := by
      intro Z hZ
      refine htouch {Z} ?_ (Finset.singleton_nonempty _)
      rw [Finset.singleton_subset_iff]
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hZ
    have hpig : 2 ≤ (E4.filter (fun e => 2 ≤ (e ∩ A).card)).card ∨
        2 ≤ (E4.filter (fun e => 2 ≤ (e ∩ B).card)).card ∨
        2 ≤ (E4.filter (fun e => 2 ≤ (e ∩ C).card)).card := by
      have hsub : E4 ⊆ E4.filter (fun e => 2 ≤ (e ∩ A).card) ∪
          E4.filter (fun e => 2 ≤ (e ∩ B).card) ∪ E4.filter (fun e => 2 ≤ (e ∩ C).card) := by
        intro e he
        have := hsum e he
        simp only [Finset.mem_union, Finset.mem_filter, he, true_and]
        omega
      have h1 := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
      have h2 := Finset.card_union_le (E4.filter (fun e => 2 ≤ (e ∩ A).card))
        (E4.filter (fun e => 2 ≤ (e ∩ B).card))
      omega
    rcases hpig with h | h | h
    · exact caseB gA gB gC hE hsum (fun e he => by have := (h4 e he).1; omega)
        (t1 B (by simp)) (t1 C (by simp)) h
    · exact (caseB gB gC gA hE hsumB (fun e he => by have := (h4 e he).2.1; omega)
        (t1 C (by simp)) (t1 A (by simp)) h).rot.rot
    · exact (caseB gC gA gB hE hsumC (fun e he => by have := (h4 e he).2.2; omega)
        (t1 A (by simp)) (t1 B (by simp)) h).rot

end Cases

/-! ## the Proposition -/

/-- **Section 5 Proposition.** -/
theorem section5 (H : Hypergraph) (hviol : 3 * (H.V.card + H.E.card) < 16 * H.τ)
    (hmin : ∀ G : Hypergraph, 3 * (G.V.card + G.E.card) < 16 * G.τ →
      H.V.card + H.E.card ≤ G.V.card + G.E.card) :
    H.maxDeg = 4 ∧ H.Φ = -1 ∧ ∀ v ∈ H.V, H.deg v = 4 →
      (H.delV v).Connected ∧ (H.delV v).Critical ∧ (H.delV v).Φ = 0 := by
  have IH : ∀ G : Hypergraph, G.V.card + G.E.card < H.V.card + H.E.card → 0 ≤ G.Φ := by
    intro G hG
    by_contra h
    have h' : 3 * (G.V.card + G.E.card) < 16 * G.τ := by
      simp only [Φ] at h; omega
    have := hmin G h'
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
        refine Finset.sum_nonneg fun C hC => IH _ ?_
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
    have h2 := IH (H.delE e) (by change H.V.card + _ < _; omega)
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
      obtain ⟨T, hT, hmeet⟩ := gadgetΦ (G := K.restrict C) (le_of_eq (hzero C hC))
        (fun G' hG' => IH G' (by
          change G'.V.card + G'.E.card ≤ C.card + (K.restrict C).E.card + 5 at hG'
          omega))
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
  refine ⟨hmax, ?_, fun v hv hd => (main v hv hd).2⟩
  obtain ⟨v, hv, hd⟩ := hexists
  exact (main v hv hd).1

end Hypergraph
