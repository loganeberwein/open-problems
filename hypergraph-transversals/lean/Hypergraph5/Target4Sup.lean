import Hypergraph5.Target4

/-!
# Target 4, the supremum bound: `1440 τ ≤ 491 n` for every 4-regular hypergraph

The per-component inequality `1440 τ ≤ 491 n + 5` does not by itself give
`sup τ/n ≤ 491/1440`.  The `+5` is removed here by an exchange argument: a set `X` with
`16 |X| = n − 1` can always be enlarged by one.
-/

namespace Hypergraph

variable {H : Hypergraph}

theorem mem_star {x y : ℕ} : y ∈ H.star x ↔ ∃ e ∈ H.E, x ∈ e ∧ y ∈ e := by
  simp only [star, Finset.mem_biUnion, Finset.mem_filter, id_eq, and_assoc]

/-- a connected 4-regular hypergraph has an independent set with `n ≤ 16 |X|` -/
theorem exists_indep_sixteen (hcon : H.Connected) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    ∃ X ⊆ H.V, H.Indep X ∧ H.V.card ≤ 16 * X.card := by
  classical
  obtain ⟨X, hXD, hXi, hXc⟩ := exists_indep4 hcon (fun v hv => (h4 v hv).le)
  have hXV : X ⊆ H.V := hXD.trans (Finset.filter_subset _ _)
  have hD : H.V.filter (fun v => H.deg v = 4) = H.V := Finset.filter_true_of_mem h4
  rw [hD] at hXc
  by_cases hdone : H.V.card ≤ 16 * X.card
  · exact ⟨X, hXV, hXi, hdone⟩
  have hn : H.V.card = 16 * X.card + 1 := by omega
  have hself : ∀ v ∈ H.V, v ∈ H.star v := by
    intro v hv
    have := h4 v hv
    obtain ⟨e, he⟩ : (H.E.filter (fun e => v ∈ e)).Nonempty := by
      rw [← Finset.card_pos]; change 0 < H.deg v; omega
    obtain ⟨he, hve⟩ := Finset.mem_filter.1 he
    exact mem_star.2 ⟨e, he, hve, hve⟩
  have hstarV : ∀ x, H.star x ⊆ H.V := by
    intro x y hy
    obtain ⟨e, he, _, hye⟩ := mem_star.1 hy
    exact H.subset e he hye
  -- if `X` does not dominate, it can be enlarged directly
  by_cases hdom : ∀ v ∈ H.V, ∃ x ∈ X, v ∈ H.star x
  swap
  · push Not at hdom
    obtain ⟨v, hv, hfree⟩ := hdom
    have hvX : v ∉ X := fun h => hfree v h (hself v hv)
    have key : ∀ x ∈ X, ∀ e ∈ H.E, x ∈ e → v ∈ e → False := fun x hx e he hxe hve =>
      hfree x hx (mem_star.2 ⟨e, he, hxe, hve⟩)
    refine ⟨insert v X, Finset.insert_subset hv hXV, ?_, ?_⟩
    · intro a ha b hb e he hae hbe
      rcases Finset.mem_insert.1 ha with h | h <;> rcases Finset.mem_insert.1 hb with h' | h'
      · rw [h, h']
      · exact (key b h' e he hbe (h ▸ hae)).elim
      · exact (key a h e he hae (h' ▸ hbe)).elim
      · exact hXi a h b h' e he hae hbe
    · rw [Finset.card_insert_of_notMem hvX]; omega
  -- some `x ∈ X` has a full star, all but at most one vertex of which are private
  set k : ℕ → ℕ := fun v => (X.filter (fun x => v ∈ H.star x)).card with hk
  set priv : ℕ → Finset ℕ := fun x => H.V.filter (fun v => v ∈ H.star x ∧ k v = 1) with hpriv
  have hS1 : ∑ x ∈ X, (H.star x).card = ∑ v ∈ H.V, k v := by
    have : ∀ x ∈ X, (H.star x).card = (H.V.filter (fun v => v ∈ H.star x)).card := by
      intro x _
      rw [Finset.filter_mem_eq_inter, Finset.inter_eq_right.2 (hstarV x)]
    rw [Finset.sum_congr rfl this]
    simp only [hk, Finset.card_filter]
    rw [Finset.sum_comm]
  have hS2 : ∑ x ∈ X, (priv x).card = ∑ v ∈ H.V, (if k v = 1 then 1 else 0) := by
    simp only [hpriv, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    by_cases h : k v = 1
    · simp only [h, and_true, if_true]
      rw [← Finset.card_filter]
      exact h
    · simp [h]
  obtain ⟨x, hxX, hbig⟩ : ∃ x ∈ X, 33 ≤ (priv x).card + (H.star x).card := by
    by_contra h
    push Not at h
    have h1 : ∑ x ∈ X, ((priv x).card + (H.star x).card) ≤ ∑ _x ∈ X, 32 :=
      Finset.sum_le_sum fun x hx => by have := h x hx; omega
    rw [Finset.sum_add_distrib, hS1, hS2, ← Finset.sum_add_distrib, Finset.sum_const,
      smul_eq_mul] at h1
    have h2 : ∑ _v ∈ H.V, 2 ≤ ∑ v ∈ H.V, ((if k v = 1 then 1 else 0) + k v) := by
      refine Finset.sum_le_sum fun v hv => ?_
      obtain ⟨y, hy, hvy⟩ := hdom v hv
      have : 0 < k v := Finset.card_pos.2 ⟨y, Finset.mem_filter.2 ⟨hy, hvy⟩⟩
      split_ifs <;> omega
    rw [Finset.sum_const, smul_eq_mul] at h2
    omega
  have hxV := hXV hxX
  have hprivS : priv x ⊆ H.star x := fun v hv => (Finset.mem_filter.1 hv).2.1
  have hstar17 : (H.star x).card = 17 := by
    have h1 := H.card_star_le x
    rw [h4 x hxV] at h1
    have h2 := Finset.card_le_card hprivS
    omega
  have hpriv16 : 16 ≤ (priv x).card := by omega
  set Ex := H.E.filter (fun e => x ∈ e) with hEx
  have hExc : Ex.card = 4 := h4 x hxV
  have hErase : ∀ e ∈ Ex, (e.erase x).card = 4 := by
    intro e he
    obtain ⟨he, hxe⟩ := Finset.mem_filter.1 he
    rw [Finset.card_erase_of_mem hxe, H.uniform e he]
  -- the edges at `x` meet only in `x`
  have huniq : ∀ e ∈ Ex, ∀ f ∈ Ex, ∀ y, y ≠ x → y ∈ e → y ∈ f → e = f := by
    intro e he f hf y hyx hye hyf
    by_contra hne
    have h1 : H.star x ⊆ insert x ((f.erase x).erase y
        ∪ (Ex.erase f).biUnion (fun g => g.erase x)) := by
      intro z hz
      obtain ⟨g, hg, hxg, hzg⟩ := mem_star.1 hz
      rw [Finset.mem_insert, Finset.mem_union]
      by_cases hzx : z = x
      · exact Or.inl hzx
      refine Or.inr ?_
      have hgE : g ∈ Ex := Finset.mem_filter.2 ⟨hg, hxg⟩
      by_cases hgf : g = f
      · by_cases hzy : z = y
        · exact Or.inr (Finset.mem_biUnion.2 ⟨e, Finset.mem_erase.2 ⟨hne, he⟩,
            Finset.mem_erase.2 ⟨hzx, hzy ▸ hye⟩⟩)
        · exact Or.inl (Finset.mem_erase.2 ⟨hzy, Finset.mem_erase.2 ⟨hzx, hgf ▸ hzg⟩⟩)
      · exact Or.inr (Finset.mem_biUnion.2 ⟨g, Finset.mem_erase.2 ⟨hgf, hgE⟩,
          Finset.mem_erase.2 ⟨hzx, hzg⟩⟩)
    have h2 : ((Ex.erase f).biUnion (fun g => g.erase x)).card ≤ 12 := by
      refine Finset.card_biUnion_le.trans ?_
      rw [Finset.sum_congr rfl (fun g hg => hErase g (Finset.mem_of_mem_erase hg)),
        Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hf, hExc]
    have h3 := Finset.card_erase_add_one (Finset.mem_erase.2 ⟨hyx, hyf⟩ : y ∈ f.erase x)
    rw [hErase f hf] at h3
    have h4' := (Finset.card_le_card h1).trans (Finset.card_insert_le _ _)
    have h5 := Finset.card_union_le ((f.erase x).erase y)
      ((Ex.erase f).biUnion (fun g => g.erase x))
    omega
  have hxstar : x ∈ H.star x := hself x hxV
  obtain ⟨w, hwS, hwx, hwpriv⟩ : ∃ w ∈ H.star x, w ≠ x ∧
      ∀ v ∈ H.star x, v ≠ w → v ∈ priv x := by
    have hxpriv : x ∈ priv x := by
      refine Finset.mem_filter.2 ⟨hxV, hxstar, ?_⟩
      refine Finset.card_eq_one.2 ⟨x, ?_⟩
      ext y
      rw [Finset.mem_filter, Finset.mem_singleton]
      constructor
      · rintro ⟨hy, h⟩
        obtain ⟨e, he, hye, hxe⟩ := mem_star.1 h
        exact hXi y hy x hxX e he hye hxe
      · rintro rfl
        exact ⟨hxX, hxstar⟩
    have hsd : (H.star x \ priv x).card ≤ 1 := by
      rw [Finset.card_sdiff_of_subset hprivS]; omega
    rcases (H.star x \ priv x).eq_empty_or_nonempty with h | ⟨w, hw⟩
    · obtain ⟨w, hw⟩ : ((H.star x).erase x).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hxstar]; omega
      refine ⟨w, Finset.mem_of_mem_erase hw, Finset.ne_of_mem_erase hw, fun v hv _ => ?_⟩
      by_contra hv'
      have : v ∈ H.star x \ priv x := Finset.mem_sdiff.2 ⟨hv, hv'⟩
      rw [h] at this
      exact Finset.notMem_empty _ this
    · obtain ⟨hwS, hwp⟩ := Finset.mem_sdiff.1 hw
      refine ⟨w, hwS, fun h => hwp (h ▸ hxpriv), fun v hv hvw => ?_⟩
      by_contra hv'
      exact hvw (Finset.card_le_one.1 hsd v (Finset.mem_sdiff.2 ⟨hv, hv'⟩) w hw)
  set P := ((H.star x).erase x).erase w with hP
  have hPm : ∀ y, y ∈ P ↔ y ≠ w ∧ y ≠ x ∧ y ∈ H.star x := by
    intro y; rw [hP, Finset.mem_erase, Finset.mem_erase]
  have hPc : P.card = 15 := by
    rw [hP, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hwx, hwS⟩),
      Finset.card_erase_of_mem hxstar, hstar17]
  have hPpriv : ∀ y ∈ P, y ∈ priv x := fun y hy =>
    hwpriv y ((hPm y).1 hy).2.2 ((hPm y).1 hy).1
  have hg : ∀ y, ∃ g, y ∈ P → g ∈ Ex ∧ y ∈ g := by
    intro y
    by_cases hy : y ∈ P
    · obtain ⟨e, he, hxe, hye⟩ := mem_star.1 ((hPm y).1 hy).2.2
      exact ⟨e, fun _ => ⟨Finset.mem_filter.2 ⟨he, hxe⟩, hye⟩⟩
    · exact ⟨∅, fun h => absurd h hy⟩
  choose gf hgf using hg
  have hgu : ∀ y ∈ P, ∀ e ∈ Ex, y ∈ e → e = gf y := fun y hy e he hye =>
    huniq e he _ (hgf y hy).1 y ((hPm y).1 hy).2.1 hye (hgf y hy).2
  -- two members of `P` lie in no common edge
  have hfree : ∃ y ∈ P, ∃ z ∈ P, y ≠ z ∧ ∀ e ∈ H.E, y ∈ e → z ∈ e → False := by
    by_contra hno
    have hadj : ∀ y ∈ P, ∀ z ∈ P, y ≠ z → ∃ e ∈ H.E, y ∈ e ∧ z ∈ e := by
      intro y hy z hz hyz
      by_contra h
      exact hno ⟨y, hy, z, hz, hyz, fun e he h1 h2 => h ⟨e, he, h1, h2⟩⟩
    set O : ℕ → Finset (Finset ℕ) := fun y => (H.E.filter (fun e => y ∈ e)).erase (gf y) with hO
    have hOm : ∀ y f, f ∈ O y ↔ f ≠ gf y ∧ f ∈ H.E ∧ y ∈ f := by
      intro y f; rw [hO, Finset.mem_erase, Finset.mem_filter]
    have hOc : ∀ y ∈ P, (O y).card = 3 := by
      intro y hy
      have hmem : gf y ∈ H.E.filter (fun e => y ∈ e) :=
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 (hgf y hy).1).1, (hgf y hy).2⟩
      have h1 := h4 y (hstarV x ((hPm y).1 hy).2.2)
      unfold Hypergraph.deg at h1
      rw [hO]
      simp only
      rw [Finset.card_erase_of_mem hmem, h1]
    have hUc : ∀ y ∈ P, ∀ Q ⊆ O y, (Q.biUnion (fun f => f.erase y)).card ≤ 4 * Q.card := by
      intro y _ Q hQ
      refine Finset.card_biUnion_le.trans (le_of_eq ?_)
      rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun f hf => ?_
      obtain ⟨_, hfE, hyf⟩ := (hOm y f).1 (hQ hf)
      rw [Finset.card_erase_of_mem hyf, H.uniform f hfE]
    have hPU : ∀ y ∈ P, P \ gf y ⊆ (O y).biUnion (fun f => f.erase y) := by
      intro y hy z hz
      obtain ⟨hzP, hzg⟩ := Finset.mem_sdiff.1 hz
      have hyz : y ≠ z := fun h => hzg (h ▸ (hgf y hy).2)
      obtain ⟨e, he, hye, hze⟩ := hadj y hy z hzP hyz
      refine Finset.mem_biUnion.2 ⟨e, (hOm y e).2 ⟨fun h => hzg (h ▸ hze), he, hye⟩,
        Finset.mem_erase.2 ⟨hyz.symm, hze⟩⟩
    obtain ⟨e0, he0, hwe0⟩ : ∃ e ∈ Ex, w ∈ e := by
      obtain ⟨e, he, hxe, hwe⟩ := mem_star.1 hwS
      exact ⟨e, Finset.mem_filter.2 ⟨he, hxe⟩, hwe⟩
    have hePf : ∀ g ∈ Ex, P ∩ g = (g.erase x).erase w := by
      intro g hg
      obtain ⟨hgE, hxg⟩ := Finset.mem_filter.1 hg
      ext z
      rw [Finset.mem_inter, hPm, Finset.mem_erase, Finset.mem_erase]
      constructor
      · rintro ⟨⟨h1, h2, _⟩, h3⟩; exact ⟨h1, h2, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨⟨h1, h2, mem_star.2 ⟨g, hgE, hxg, h3⟩⟩, h3⟩
    set A := (e0.erase x).erase w with hA
    have hAc : A.card = 3 := by
      rw [hA, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hwx, hwe0⟩), hErase e0 he0]
    have hAP : A ⊆ P := by
      rw [hA, ← hePf e0 he0]; exact Finset.inter_subset_left
    have hAe0 : ∀ a ∈ A, a ∈ e0 := fun a ha =>
      Finset.mem_of_mem_erase (Finset.mem_of_mem_erase ha)
    have hgfA : ∀ a ∈ A, gf a = e0 := fun a ha => (hgu a (hAP ha) e0 he0 (hAe0 a ha)).symm
    set B := P \ A with hB
    have hBP : B ⊆ P := Finset.sdiff_subset
    have hBc : B.card = 12 := by
      rw [hB, Finset.card_sdiff_of_subset hAP, hPc, hAc]
    have hBe0 : ∀ b ∈ B, b ∉ e0 := by
      intro b hb h
      obtain ⟨hbP, hbA⟩ := Finset.mem_sdiff.1 hb
      exact hbA (hA ▸ hePf e0 he0 ▸ Finset.mem_inter.2 ⟨hbP, h⟩)
    -- the edges at a member of `A`, other than `e0`, consist of members of `B`
    have hOA : ∀ a ∈ A, ∀ f ∈ O a, f.erase a ⊆ B := by
      intro a ha f hf
      have haP := hAP ha
      have hBU : B ⊆ (O a).biUnion (fun f => f.erase a) := by
        intro b hb
        refine hPU a haP (Finset.mem_sdiff.2 ⟨hBP hb, ?_⟩)
        rw [hgfA a ha]; exact hBe0 b hb
      have hle := hUc a haP (O a) (Finset.Subset.refl _)
      rw [hOc a haP] at hle
      have heq := Finset.eq_of_subset_of_card_le hBU (by omega)
      rw [heq]
      exact Finset.subset_biUnion_of_mem (fun f => f.erase a) hf
    set Fs := A.biUnion O with hFs
    have hsame : ∀ a ∈ A, ∀ f ∈ O a, ∀ a' ∈ A, a' ∈ f → a' = a := by
      intro a ha f hf a' ha' ha'f
      by_contra hne
      have := hOA a ha f hf (Finset.mem_erase.2 ⟨hne, ha'f⟩)
      exact (Finset.mem_sdiff.1 this).2 ha'
    have hFsc : Fs.card = 9 := by
      rw [hFs, Finset.card_biUnion, Finset.sum_congr rfl (fun a ha => hOc a (hAP ha)),
        Finset.sum_const, smul_eq_mul, hAc]
      intro a ha a' ha' hne
      refine Finset.disjoint_left.2 fun f hf hf' => hne ?_
      exact hsame a' ha' f hf' a ha ((hOm a f).1 hf).2.2
    have hFsx : ∀ f ∈ Fs, f ∈ H.E ∧ x ∉ f := by
      intro f hf
      obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.1 hf
      refine ⟨((hOm a f).1 hfa).2.1, fun hxf => ?_⟩
      have hax : a ≠ x := ((hPm a).1 (hAP ha)).2.1
      have := hBP (hOA a ha f hfa (Finset.mem_erase.2 ⟨hax.symm, hxf⟩))
      exact ((hPm x).1 this).2.1 rfl
    have hOB : ∀ b ∈ B, O b ⊆ Fs := by
      intro b hb
      have hbP := hBP hb
      have hch : ∀ a, ∃ f, a ∈ A → f ∈ O a ∧ b ∈ f := by
        intro a
        by_cases ha : a ∈ A
        · have hab : a ≠ b := fun h => (Finset.mem_sdiff.1 hb).2 (h ▸ ha)
          obtain ⟨f, hf, haf, hbf⟩ := hadj a (hAP ha) b hbP hab
          refine ⟨f, fun _ => ⟨(hOm a f).2 ⟨?_, hf, haf⟩, hbf⟩⟩
          rw [hgfA a ha]; exact fun h => hBe0 b hb (h ▸ hbf)
        · exact ⟨∅, fun h => absurd h ha⟩
      choose φ hφ using hch
      have himg : A.image φ ⊆ O b := by
        intro f hf
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
        obtain ⟨h1, h2⟩ := hφ a ha
        obtain ⟨hne, hfE, haf⟩ := (hOm a _).1 h1
        refine (hOm b _).2 ⟨fun h => ?_, hfE, h2⟩
        have hagb : a ∈ gf b := h ▸ haf
        have h3 : gf b = gf a := hgu a (hAP ha) _ (hgf b hbP).1 hagb
        rw [hgfA a ha] at h3
        exact hBe0 b hb (h3 ▸ (hgf b hbP).2)
      have hinj : Set.InjOn φ A := by
        intro a ha a' ha' h
        have h1 := (hφ a ha).1
        have h2 := (hφ a' ha').1
        exact hsame a' ha' _ h2 a ha (h ▸ ((hOm a _).1 h1).2.2)
      have heq : A.image φ = O b := Finset.eq_of_subset_of_card_le himg
        (by rw [Finset.card_image_of_injOn hinj, hAc, hOc b hbP])
      intro f hf
      rw [← heq] at hf
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hf
      exact Finset.mem_biUnion.2 ⟨a, ha, (hφ a ha).1⟩
    set W : Finset ℕ → Finset ℕ := fun f =>
      B.filter (fun b => b ∈ f ∧ ∃ b' ∈ f, b' ∈ B ∧ b' ≠ b ∧ gf b' = gf b) with hW
    have hW2 : ∀ f ∈ Fs, 2 ≤ (W f).card := by
      intro f hf
      obtain ⟨a, ha, hfa⟩ := Finset.mem_biUnion.1 hf
      have hsub := hOA a ha f hfa
      obtain ⟨_, hfE, haf⟩ := (hOm a f).1 hfa
      have h3 : (Ex.erase e0).card < (f.erase a).card := by
        rw [Finset.card_erase_of_mem he0, hExc, Finset.card_erase_of_mem haf, H.uniform f hfE]
        omega
      obtain ⟨b, hb, b', hb', hne, heq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to h3
        (f := gf) (fun b hb => by
          have hbB := hsub hb
          refine Finset.mem_erase.2 ⟨fun h => hBe0 b hbB (h ▸ (hgf b (hBP hbB)).2),
            (hgf b (hBP hbB)).1⟩)
      have m1 : b ∈ W f := Finset.mem_filter.2 ⟨hsub hb, Finset.mem_of_mem_erase hb,
        b', Finset.mem_of_mem_erase hb', hsub hb', hne.symm, heq.symm⟩
      have m2 : b' ∈ W f := Finset.mem_filter.2 ⟨hsub hb', Finset.mem_of_mem_erase hb',
        b, Finset.mem_of_mem_erase hb, hsub hb, hne, heq⟩
      exact Finset.one_lt_card.2 ⟨b, m1, b', m2, hne⟩
    have hWd : (Fs : Set (Finset ℕ)).PairwiseDisjoint W := by
      intro f1 hf1 f2 hf2 hne
      refine Finset.disjoint_left.2 fun b h1 h2 => ?_
      obtain ⟨hbB, hbf1, b1, hb1f, hb1B, hb1b, hg1⟩ := Finset.mem_filter.1 h1
      obtain ⟨_, hbf2, b2, hb2f, hb2B, hb2b, hg2⟩ := Finset.mem_filter.1 h2
      have hbP := hBP hbB
      have hmemO : ∀ f ∈ Fs, b ∈ f → f ∈ O b := by
        intro f hf hbf
        refine (hOm b f).2 ⟨fun h => ?_, (hFsx f hf).1, hbf⟩
        exact (hFsx f hf).2 (h ▸ (Finset.mem_filter.1 (hgf b hbP).1).2)
      have hm1 := hmemO f1 hf1 hbf1
      have hm2 := hmemO f2 hf2 hbf2
      set U := (O b).biUnion (fun f => f.erase b) with hU
      have hgfe : gf b ≠ e0 := fun h => hBe0 b hbB (h ▸ (hgf b hbP).2)
      have hwg : w ∉ gf b := fun h =>
        hgfe (huniq _ (hgf b hbP).1 e0 he0 w hwx h hwe0)
      have h11 : (P \ gf b).card = 11 := by
        have h1' := Finset.card_sdiff_add_card_inter P (gf b)
        rw [hePf _ (hgf b hbP).1, Finset.erase_eq_of_notMem
          (fun h => hwg (Finset.mem_of_mem_erase h)), hErase _ (hgf b hbP).1, hPc] at h1'
        omega
      have hin : ∀ b' ∈ B, gf b' = gf b → b' ∉ P \ gf b := by
        intro b' hb' h hm
        exact (Finset.mem_sdiff.1 hm).2 (h ▸ (hgf b' (hBP hb')).2)
      have hUmem : ∀ f ∈ O b, ∀ z ∈ f, z ≠ b → z ∈ U := fun f hf z hz hzb =>
        Finset.mem_biUnion.2 ⟨f, hf, Finset.mem_erase.2 ⟨hzb, hz⟩⟩
      have hb1U := hUmem f1 hm1 b1 hb1f hb1b
      have hb2U := hUmem f2 hm2 b2 hb2f hb2b
      have hPU' := hPU b hbP
      by_cases h12 : b1 = b2
      · have h13 : insert b1 (P \ gf b) ⊆ U := Finset.insert_subset hb1U hPU'
        have h14 := Finset.card_le_card h13
        rw [Finset.card_insert_of_notMem (hin b1 hb1B hg1), h11] at h14
        have h15 : U ⊆ ((O b).erase f2).biUnion (fun f => f.erase b)
            ∪ (f2.erase b).erase b1 := by
          intro z hz
          obtain ⟨f, hf, hzf⟩ := Finset.mem_biUnion.1 hz
          rw [Finset.mem_union]
          by_cases hff : f = f2
          · by_cases hzb1 : z = b1
            · refine Or.inl (Finset.mem_biUnion.2 ⟨f1, Finset.mem_erase.2 ⟨hne, hm1⟩,
                Finset.mem_erase.2 ⟨hzb1 ▸ hb1b, hzb1 ▸ hb1f⟩⟩)
            · exact Or.inr (Finset.mem_erase.2 ⟨hzb1, hff ▸ hzf⟩)
          · exact Or.inl (Finset.mem_biUnion.2 ⟨f, Finset.mem_erase.2 ⟨hff, hf⟩, hzf⟩)
        have h16 := hUc b hbP _ (Finset.erase_subset f2 (O b))
        rw [Finset.card_erase_of_mem hm2, hOc b hbP] at h16
        have h17 : b1 ∈ f2.erase b := Finset.mem_erase.2 ⟨hb1b, h12 ▸ hb2f⟩
        have h18 := Finset.card_erase_add_one h17
        rw [Finset.card_erase_of_mem hbf2, H.uniform f2 (hFsx f2 hf2).1] at h18
        have h19 := (Finset.card_le_card h15).trans (Finset.card_union_le _ _)
        omega
      · have h13 : insert b1 (insert b2 (P \ gf b)) ⊆ U :=
          Finset.insert_subset hb1U (Finset.insert_subset hb2U hPU')
        have h14 := Finset.card_le_card h13
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hin b2 hb2B hg2),
          h11] at h14
        · have h16 := hUc b hbP (O b) (Finset.Subset.refl _)
          rw [hOc b hbP, ← hU] at h16
          omega
        · rw [Finset.mem_insert, not_or]
          exact ⟨h12, hin b1 hb1B hg1⟩
    have h1 := Finset.sum_le_sum hW2
    rw [Finset.sum_const, smul_eq_mul, hFsc, ← Finset.card_biUnion hWd] at h1
    have h2 : (Fs.biUnion W).card ≤ B.card :=
      Finset.card_le_card (Finset.biUnion_subset.2 fun f _ => Finset.filter_subset _ _)
    omega
  -- exchange `x` for two vertices
  obtain ⟨y, hy, z, hz, hyz, hsep⟩ := hfree
  have hprivsep : ∀ v ∈ P, ∀ a ∈ X.erase x, ∀ e ∈ H.E, a ∈ e → v ∈ e → False := by
    intro v hv a ha e he hae hve
    obtain ⟨hax, haX⟩ := Finset.mem_erase.1 ha
    have h1 := (Finset.mem_filter.1 (hPpriv v hv)).2
    have m1 : x ∈ X.filter (fun a => v ∈ H.star a) :=
      Finset.mem_filter.2 ⟨hxX, h1.1⟩
    have m2 : a ∈ X.filter (fun a => v ∈ H.star a) :=
      Finset.mem_filter.2 ⟨haX, mem_star.2 ⟨e, he, hae, hve⟩⟩
    exact hax (Finset.card_le_one.1 (le_of_eq h1.2) a m2 x m1)
  have hPX : ∀ v ∈ P, v ∉ X.erase x := by
    intro v hv h
    have hvV := hstarV x ((hPm v).1 hv).2.2
    obtain ⟨e, he, hve, _⟩ := mem_star.1 (hself v hvV)
    exact hprivsep v hv v h e he hve hve
  refine ⟨insert y (insert z (X.erase x)), ?_, ?_, ?_⟩
  · exact Finset.insert_subset (hstarV x ((hPm y).1 hy).2.2)
      (Finset.insert_subset (hstarV x ((hPm z).1 hz).2.2)
        ((Finset.erase_subset _ _).trans hXV))
  · intro a ha b hb e he hae hbe
    have hsplit : ∀ c, c ∈ insert y (insert z (X.erase x)) → c = y ∨ c = z ∨ c ∈ X.erase x := by
      intro c hc
      simpa only [Finset.mem_insert] using hc
    rcases hsplit a ha with h | h | h <;> rcases hsplit b hb with h' | h' | h'
    · rw [h, h']
    · exact (hsep e he (h ▸ hae) (h' ▸ hbe)).elim
    · exact (hprivsep y hy b h' e he hbe (h ▸ hae)).elim
    · exact (hsep e he (h' ▸ hbe) (h ▸ hae)).elim
    · rw [h, h']
    · exact (hprivsep z hz b h' e he hbe (h ▸ hae)).elim
    · exact (hprivsep y hy a h e he hae (h' ▸ hbe)).elim
    · exact (hprivsep z hz a h e he hae (h' ▸ hbe)).elim
    · exact hXi a (Finset.mem_of_mem_erase h) b (Finset.mem_of_mem_erase h') e he hae hbe
  · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem (hPX z hz)]
    · have := Finset.card_erase_add_one hxX
      omega
    · rw [Finset.mem_insert, not_or]
      exact ⟨hyz, hPX y hy⟩

/-- a connected 4-regular hypergraph satisfies `1440 τ ≤ 491 n` -/
theorem fourRegular_connected (H : Hypergraph) (hcon : H.Connected)
    (h4 : ∀ v ∈ H.V, H.deg v = 4) : 1440 * H.τ ≤ 491 * H.V.card := by
  obtain ⟨X, hXV, hXi, hXc⟩ := exists_indep_sixteen hcon h4
  have hdeg : ∑ x ∈ X, H.deg x = 4 * X.card := by
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun x hx => h4 x (hXV hx)
  have hE := card_delSet_E hXi
  have hV : (H.delSet X).V.card + X.card = H.V.card := Finset.card_sdiff_add_card_eq_card hXV
  have h1 := (H.delSet X).theorem1
  have h2 := τ_le_delSet hXV
  have h3 := H.sum_deg
  rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul] at h3
  omega

/-- every 4-regular 5-uniform hypergraph satisfies `1440 τ ≤ 491 n` -/
theorem fourRegular_sup (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    1440 * H.τ ≤ 491 * H.V.card := by
  have hP := H.isPartition_comps
  have : ∀ C ∈ H.comps, 1440 * (H.restrict C).τ ≤ 491 * C.card := by
    intro C hC
    refine fourRegular_connected _ (connected_restrict hC) fun x hx => ?_
    exact (deg_restrict (comp_closed hC) hx).trans (h4 x (comp_subset hC hx))
  have := Finset.sum_le_sum this
  rwa [← Finset.mul_sum, ← Finset.mul_sum, hP.sum_τ, hP.sum_card_V] at this

/-- the values `τ/n` of nonempty 4-regular 5-uniform hypergraphs -/
def ratios4 : Set ℝ :=
  {r | ∃ H : Hypergraph, H.V.Nonempty ∧ (∀ v ∈ H.V, H.deg v = 4) ∧
    r = (H.τ : ℝ) / H.V.card}

/-- the supremum of `τ/n` over 4-regular 5-uniform hypergraphs is at most `491/1440` -/
theorem sSup_ratios4_le : sSup ratios4 ≤ 491 / 1440 := by
  refine Real.sSup_le ?_ (by norm_num)
  rintro r ⟨H, hne, h4, rfl⟩
  have h := H.fourRegular_sup h4
  have hn : (0 : ℝ) < H.V.card := by exact_mod_cast hne.card_pos
  rw [div_le_iff₀ hn]
  have h' : (1440 : ℝ) * H.τ ≤ 491 * H.V.card := by exact_mod_cast h
  linarith

end Hypergraph
