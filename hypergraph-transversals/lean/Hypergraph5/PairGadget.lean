import Hypergraph5.Theta3

/-!
# The pair gadget, for `k`-uniform hypergraphs

Two traces `A`, `B` that no minimum transversal of `C` meets together can be shrunk to `μ`
vertices and completed by `k - μ` new vertices to two new edges. The result is connected,
critical, has maximum degree at most 3, and has one more transversal and two more edges.
-/

namespace HypergraphK

variable {k : ℕ} [NeZero k]

/-- **Lemma 5 (pair gadget).** -/
theorem pair_gadget (C : HypergraphK k) (hcon : C.Connected) (hc : C.Critical)
    (hΔ : ∀ v ∈ C.V, C.deg v ≤ 3) (A B : Finset ℕ)
    (hA : ∀ a ∈ A, (∃ e ∈ C.E, a ∈ e) ∧ C.deg a ≤ 2)
    (hB : ∀ b ∈ B, (∃ e ∈ C.E, b ∈ e) ∧ C.deg b ≤ 2)
    (hsep : ∀ Q, C.MinT Q → (A ∩ Q).Nonempty → (B ∩ Q).Nonempty → False)
    (μ : ℕ) (h1 : 1 ≤ μ) (h2 : μ < k) (hAμ : μ ≤ A.card) (hBμ : μ ≤ B.card) :
    ∃ C' : HypergraphK k, C'.Connected ∧ C'.Critical ∧ (∀ v ∈ C'.V, C'.deg v ≤ 3) ∧
      C'.τ = C.τ + 1 ∧ C'.E.card = C.E.card + 2 ∧
      C'.defect = C.defect + k - 3 * μ := by
  classical
  -- every vertex of an edge lies in a minimum transversal, so `A` and `B` are disjoint
  have hmin : ∀ x, (∃ e ∈ C.E, x ∈ e) → ∃ Q, C.MinT Q ∧ x ∈ Q := by
    rintro x ⟨e, he, hx⟩
    exact lemmaA hc he hx
  have hAB : Disjoint A B := by
    refine Finset.disjoint_left.2 fun x hxA hxB => ?_
    obtain ⟨Q, hQ, hxQ⟩ := hmin x (hA x hxA).1
    exact hsep Q hQ ⟨x, Finset.mem_inter.2 ⟨hxA, hxQ⟩⟩ ⟨x, Finset.mem_inter.2 ⟨hxB, hxQ⟩⟩
  obtain ⟨A', hA'A, hA'c⟩ := Finset.exists_subset_card_eq hAμ
  obtain ⟨B', hB'B, hB'c⟩ := Finset.exists_subset_card_eq hBμ
  have hAV : A' ⊆ C.V := fun a ha => by
    obtain ⟨e, he, hae⟩ := (hA a (hA'A ha)).1
    exact C.subset e he hae
  have hBV : B' ⊆ C.V := fun b hb => by
    obtain ⟨e, he, hbe⟩ := (hB b (hB'B hb)).1
    exact C.subset e he hbe
  have hA'B' : Disjoint A' B' := hAB.mono hA'A hB'B
  obtain ⟨X, hXc, hXV⟩ : ∃ X : Finset ℕ, X.card = k - μ ∧ Disjoint X C.V := by
    refine ⟨Finset.Ico (C.V.sup id + 1) (C.V.sup id + 1 + (k - μ)), by simp, ?_⟩
    refine Finset.disjoint_left.2 fun x hx hxV => ?_
    have h3 : x ≤ C.V.sup id := Finset.le_sup (f := id) hxV
    rw [Finset.mem_Ico] at hx
    omega
  have hXne : X.Nonempty := Finset.card_pos.1 (by omega)
  have hA'ne : A'.Nonempty := Finset.card_pos.1 (by omega)
  have hB'ne : B'.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨x0, hx0⟩ := hXne
  have hx0V : x0 ∉ C.V := Finset.disjoint_left.1 hXV hx0
  set e1 := A' ∪ X with he1
  set e2 := B' ∪ X with he2
  have hcard : ∀ S : Finset ℕ, S ⊆ C.V → S.card = μ → (S ∪ X).card = k := fun S hS hSc => by
    rw [Finset.card_union_of_disjoint (hXV.symm.mono_left hS)]; omega
  have he1C : e1 ∉ C.E := fun h =>
    hx0V (C.subset _ h (Finset.mem_union_right _ hx0))
  have he2C : e2 ∉ C.E := fun h =>
    hx0V (C.subset _ h (Finset.mem_union_right _ hx0))
  have he12 : e1 ≠ e2 := by
    intro h
    obtain ⟨a, ha⟩ := hA'ne
    have : a ∈ e2 := h ▸ Finset.mem_union_left _ ha
    rcases Finset.mem_union.1 this with h3 | h3
    · exact Finset.disjoint_left.1 hA'B' ha h3
    · exact Finset.disjoint_left.1 hXV h3 (hAV ha)
  let C' : HypergraphK k :=
    { V := C.V ∪ X
      E := insert e1 (insert e2 C.E)
      subset := fun e he => by
        rcases Finset.mem_insert.1 he with h | he
        · exact h ▸ Finset.union_subset_union hAV (Finset.Subset.refl _)
        rcases Finset.mem_insert.1 he with h | he
        · exact h ▸ Finset.union_subset_union hBV (Finset.Subset.refl _)
        exact (C.subset e he).trans Finset.subset_union_left
      uniform := fun e he => by
        rcases Finset.mem_insert.1 he with h | he
        · exact h ▸ hcard A' hAV hA'c
        rcases Finset.mem_insert.1 he with h | he
        · exact h ▸ hcard B' hBV hB'c
        exact C.uniform e he }
  have hE' : C'.E = insert e1 (insert e2 C.E) := rfl
  have hV' : C'.V = C.V ∪ X := rfl
  have m1 : e1 ∈ C'.E := by rw [hE']; exact Finset.mem_insert_self _ _
  have m2 : e2 ∈ C'.E := by
    rw [hE']; exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have mC : ∀ e ∈ C.E, e ∈ C'.E := fun e he => by
    rw [hE']; exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem he)
  -- the transversal number
  have hup : ∀ Q, C.IsTransversal Q → ∀ (E' : Finset (Finset ℕ)), (∀ e ∈ E', e ∈ C'.E) →
      (insert x0 Q) ⊆ C'.V ∧ ∀ e ∈ C'.E, (e ∈ C.E ∨ e = e1 ∨ e = e2) →
        (e ∩ insert x0 Q).Nonempty := by
    intro Q hQ _ _
    refine ⟨Finset.insert_subset (Finset.mem_union_right _ hx0)
      (hQ.1.trans Finset.subset_union_left), ?_⟩
    rintro e _ (h | h | h)
    · obtain ⟨w, hw⟩ := hQ.2 e h
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.2 ⟨hw.1, Finset.mem_insert_of_mem hw.2⟩⟩
    · exact ⟨x0, Finset.mem_inter.2 ⟨h ▸ Finset.mem_union_right _ hx0, Finset.mem_insert_self _ _⟩⟩
    · exact ⟨x0, Finset.mem_inter.2 ⟨h ▸ Finset.mem_union_right _ hx0, Finset.mem_insert_self _ _⟩⟩
  have hτle : C'.τ ≤ C.τ + 1 := by
    obtain ⟨Q, hQ, hQc⟩ := C.exists_minT
    have h3 := hup Q hQ ∅ (by simp)
    have : C'.IsTransversal (insert x0 Q) := by
      refine ⟨h3.1, fun e he => h3.2 e he ?_⟩
      rw [hE', Finset.mem_insert, Finset.mem_insert] at he
      tauto
    exact (τ_le this).trans (hQc ▸ Finset.card_insert_le _ _)
  have hτge : C.τ + 1 ≤ C'.τ := by
    obtain ⟨T, hT, hTc⟩ := C'.exists_minT
    by_contra hlt
    have hTC : C.IsTransversal (T ∩ C.V) := by
      refine ⟨Finset.inter_subset_right, fun e he => ?_⟩
      obtain ⟨w, hw⟩ := hT.2 e (mC e he)
      rw [Finset.mem_inter] at hw
      exact ⟨w, Finset.mem_inter.2 ⟨hw.1, Finset.mem_inter.2 ⟨hw.2, C.subset e he hw.1⟩⟩⟩
    have h3 := τ_le hTC
    have h4 : (T ∩ C.V).card ≤ T.card := Finset.card_le_card Finset.inter_subset_left
    have h5 : T ∩ C.V = T :=
      Finset.eq_of_subset_of_card_le Finset.inter_subset_left (by omega)
    have hTV : T ⊆ C.V := Finset.inter_eq_left.1 h5
    have hmin' : C.MinT T := ⟨⟨hTV, fun e he => hT.2 e (mC e he)⟩, by
      have h6 := τ_le (H := C) (T := T) ⟨hTV, fun e he => hT.2 e (mC e he)⟩
      omega⟩
    have meet : ∀ S : Finset ℕ, (S ∪ X) ∈ C'.E → (S ∩ T).Nonempty := by
      intro S hS
      obtain ⟨w, hw⟩ := hT.2 _ hS
      rw [Finset.mem_inter] at hw
      rcases Finset.mem_union.1 hw.1 with h | h
      · exact ⟨w, Finset.mem_inter.2 ⟨h, hw.2⟩⟩
      · exact absurd (hTV hw.2) (Finset.disjoint_left.1 hXV h)
    exact hsep T hmin' ((meet A' m1).mono (Finset.inter_subset_inter_right hA'A))
      ((meet B' m2).mono (Finset.inter_subset_inter_right hB'B))
  have hτ : C'.τ = C.τ + 1 := le_antisymm hτle hτge
  refine ⟨C', ?_, ?_, ?_, hτ, ?_, ?_⟩
  · -- connected
    obtain ⟨hVne, hmincl⟩ := connected_iff.1 hcon
    refine connected_iff.2 ⟨hVne.mono Finset.subset_union_left, fun S hS hSne hcl => ?_⟩
    have hall : C.V ⊆ S → S = C'.V := by
      intro h
      obtain ⟨a, ha⟩ := hA'ne
      have h3 : e1 ⊆ S := hcl.sub_of_mem m1 (Finset.mem_union_left _ ha) (h (hAV ha))
      refine Finset.Subset.antisymm hS ?_
      rw [hV']
      exact Finset.union_subset h (Finset.subset_union_right.trans h3)
    have hclC : C.Closed (S ∩ C.V) := by
      intro e he
      rcases hcl e (mC e he) with h | h
      · exact Or.inl (Finset.subset_inter h (C.subset e he))
      · exact Or.inr (h.mono_right Finset.inter_subset_left)
    rcases (S ∩ C.V).eq_empty_or_nonempty with h | h
    · exfalso
      obtain ⟨s, hs⟩ := hSne
      have hsX : s ∈ X := by
        rcases Finset.mem_union.1 (hS hs) with h3 | h3
        · exact absurd (Finset.mem_inter.2 ⟨hs, h3⟩) (h ▸ Finset.notMem_empty s)
        · exact h3
      have h3 : e1 ⊆ S := hcl.sub_of_mem m1 (Finset.mem_union_right _ hsX) hs
      obtain ⟨a, ha⟩ := hA'ne
      exact absurd (Finset.mem_inter.2 ⟨h3 (Finset.mem_union_left _ ha), hAV ha⟩)
        (h ▸ Finset.notMem_empty a)
    · have h3 := hmincl _ Finset.inter_subset_right h hclC
      exact hall (Finset.inter_eq_right.1 h3)
  · -- critical
    have cover : ∀ f ∈ C'.E, ∀ T ⊆ C'.V, T.card ≤ C.τ →
        (∀ g ∈ C'.E, g ≠ f → (g ∩ T).Nonempty) → (C'.delE f).τ < C'.τ := by
      intro f _ T hTV hTc hT
      have : (C'.delE f).IsTransversal T := ⟨hTV, fun g hg => by
        obtain ⟨hgf, hg⟩ := Finset.mem_erase.1 hg
        exact hT g hg hgf⟩
      have := τ_le this
      omega
    -- deleting one of the two new edges
    have new : ∀ (S S' : Finset ℕ), S' ⊆ C.V → (∀ s ∈ S', ∃ e ∈ C.E, s ∈ e) → S'.Nonempty →
        (∀ g ∈ C'.E, g ≠ S ∪ X → g = S' ∪ X ∨ g ∈ C.E) → S ∪ X ∈ C'.E →
        (C'.delE (S ∪ X)).τ < C'.τ := by
      intro S S' _ hed ⟨s, hs⟩ hg hf
      obtain ⟨Q, hQ, hsQ⟩ := hmin s (hed s hs)
      refine cover _ hf Q (hQ.1.1.trans Finset.subset_union_left) (le_of_eq hQ.2) ?_
      intro g hgE hgf
      rcases hg g hgE hgf with h | h
      · exact ⟨s, Finset.mem_inter.2 ⟨h ▸ Finset.mem_union_left _ hs, hsQ⟩⟩
      · exact hQ.1.2 g h
    intro f hf
    have hf' := hf
    rw [hE', Finset.mem_insert, Finset.mem_insert] at hf'
    rcases hf' with h | h | h
    · subst h
      refine new A' B' hBV (fun b hb => (hB b (hB'B hb)).1) hB'ne (fun g hg hne => ?_) m1
      rw [hE', Finset.mem_insert, Finset.mem_insert] at hg
      rcases hg with h | h | h
      · exact absurd h hne
      · exact Or.inl h
      · exact Or.inr h
    · subst h
      refine new B' A' hAV (fun a ha => (hA a (hA'A ha)).1) hA'ne (fun g hg hne => ?_) m2
      rw [hE', Finset.mem_insert, Finset.mem_insert] at hg
      rcases hg with h | h | h
      · exact Or.inl h
      · exact absurd h hne
      · exact Or.inr h
    · obtain ⟨Q, hQ, hQc⟩ := (C.delE f).exists_minT
      have hlt := hc f h
      refine cover f hf (insert x0 Q) (Finset.insert_subset (Finset.mem_union_right _ hx0)
        (hQ.1.trans Finset.subset_union_left))
        ((Finset.card_insert_le _ _).trans (by omega)) (fun g hg hgf => ?_)
      rw [hE', Finset.mem_insert, Finset.mem_insert] at hg
      rcases hg with h' | h' | h'
      · exact ⟨x0, Finset.mem_inter.2
          ⟨h' ▸ Finset.mem_union_right _ hx0, Finset.mem_insert_self _ _⟩⟩
      · exact ⟨x0, Finset.mem_inter.2
          ⟨h' ▸ Finset.mem_union_right _ hx0, Finset.mem_insert_self _ _⟩⟩
      · obtain ⟨w, hw⟩ := hQ.2 g (Finset.mem_erase.2 ⟨hgf, h'⟩)
        rw [Finset.mem_inter] at hw
        exact ⟨w, Finset.mem_inter.2 ⟨hw.1, Finset.mem_insert_of_mem hw.2⟩⟩
  · -- maximum degree
    intro v hv
    have hdeg : C'.deg v = (insert e1 (insert e2 C.E) |>.filter (fun e => v ∈ e)).card := rfl
    rw [hdeg, Finset.filter_insert, Finset.filter_insert]
    have one : ∀ (s : Finset (Finset ℕ)) (a : Finset ℕ), (insert a s).card ≤ s.card + 1 :=
      fun s a => Finset.card_insert_le _ _
    rcases Finset.mem_union.1 hv with hvC | hvX
    · have hvX : v ∉ X := fun h => Finset.disjoint_left.1 hXV h hvC
      have i1 : v ∈ e1 ↔ v ∈ A' := by simp [he1, hvX]
      have i2 : v ∈ e2 ↔ v ∈ B' := by simp [he2, hvX]
      simp only [i1, i2]
      have h3 : C.deg v = (C.E.filter (fun e => v ∈ e)).card := rfl
      by_cases ha : v ∈ A'
      · have hb : v ∉ B' := Finset.disjoint_left.1 hA'B' ha
        have h4 := (hA v (hA'A ha)).2
        rw [if_pos ha, if_neg hb]
        exact (one _ _).trans (by omega)
      by_cases hb : v ∈ B'
      · have h4 := (hB v (hB'B hb)).2
        rw [if_neg ha, if_pos hb]
        exact (one _ _).trans (by omega)
      rw [if_neg ha, if_neg hb, ← h3]
      exact hΔ v hvC
    · have h0 : C.E.filter (fun e => v ∈ e) = ∅ := by
        refine Finset.filter_eq_empty_iff.2 fun e he h => ?_
        exact Finset.disjoint_left.1 hXV hvX (C.subset e he h)
      have i1 : v ∈ e1 := Finset.mem_union_right _ hvX
      have i2 : v ∈ e2 := Finset.mem_union_right _ hvX
      rw [if_pos i1, if_pos i2, h0]
      exact (one _ _).trans (Nat.succ_le_succ ((one _ _).trans (by simp)))
  · rw [hE', Finset.card_insert_of_notMem, Finset.card_insert_of_notMem he2C]
    rw [Finset.mem_insert]
    exact fun h => h.elim he12 he1C
  · have hE : C'.E.card = C.E.card + 2 := by
      rw [hE', Finset.card_insert_of_notMem, Finset.card_insert_of_notMem he2C]
      rw [Finset.mem_insert]
      exact fun h => h.elim he12 he1C
    have hV : C'.V.card = C.V.card + (k - μ) := by
      rw [hV', Finset.card_union_of_disjoint hXV.symm, hXc]
    unfold defect
    rw [hE, hV]
    push_cast [h2.le]
    ring

end HypergraphK
