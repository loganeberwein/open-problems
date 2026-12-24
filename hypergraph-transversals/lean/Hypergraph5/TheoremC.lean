import Hypergraph5.GreedyProb
import Hypergraph5.Indep4

/-!
# Theorem C

If the vertices of degree at least 4 span no Berge cycle of length 2 to 10, then
`16 τ ≤ 3 (n + m)`.
-/

namespace Hypergraph

open Finset

variable (H : Hypergraph)

/-- the vertices of degree at least 4 span no Berge cycle of length 2 to 10 -/
def GirthQ : Prop :=
  ∀ ℓ : ℕ, 2 ≤ ℓ → ℓ ≤ 10 → ∀ (v : ℕ → ℕ) (e : ℕ → Finset ℕ),
    Set.InjOn v (Set.Iio ℓ) → Set.InjOn e (Set.Iio ℓ) →
    (∀ i < ℓ, v i ∈ H.Q ∧ e i ∈ H.E ∧ v i ∈ e i ∧ v ((i + 1) % ℓ) ∈ e i) → False

/-- there is an independent set holding more than an eighth of the degree-4 vertices -/
theorem exists_indep_eighth (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4) (hg : H.GirthQ) :
    ∃ X ⊆ H.Q, H.Q.card ≤ 8 * X.card ∧ ∀ x ∈ X, ∀ y ∈ X, x ≠ y → ¬ H.Adj x y := by
  classical
  rcases H.Q.eq_empty_or_nonempty with hQ | hQ
  · exact ⟨∅, empty_subset _, by simp [hQ], by simp⟩
  -- every other vertex is replaced by one private copy for each edge through it
  let W := ↥H.Q ⊕ (Σ f : ↥H.E, ↥(f.1 \ H.Q))
  let I := ↥H.E
  let priv : I → Finset W := fun f =>
    (f.1 \ H.Q).attach.image fun a => Sum.inr ⟨f, a⟩
  let old : I → Finset W := fun f => (univ.filter fun q : ↥H.Q => q.1 ∈ f.1).image Sum.inl
  let inc : I → Finset W := fun f => old f ∪ priv f
  let R : Finset W := univ.image Sum.inl
  have hinl : ∀ (q : ↥H.Q) (f : I), (Sum.inl q : W) ∈ inc f ↔ q.1 ∈ f.1 := by
    intro q f
    simp [inc, old, priv, W]
  have hinr : ∀ (z : Σ f : ↥H.E, ↥(f.1 \ H.Q)) (f : I), (Sum.inr z : W) ∈ inc f ↔ z.1 = f := by
    intro z f
    simp only [inc, old, priv, mem_union, mem_image, reduceCtorEq, and_false, exists_false,
      false_or, mem_attach, true_and, Sum.inr.injEq]
    constructor
    · rintro ⟨a, rfl⟩; rfl
    · obtain ⟨g, a⟩ := z
      rintro rfl
      exact ⟨a, rfl⟩
  have h5 : ∀ f, (inc f).card = 5 := by
    intro f
    have hd : Disjoint (old f) (priv f) := by
      rw [disjoint_left]
      intro w hw hw'
      simp only [old, mem_image] at hw
      obtain ⟨q, _, rfl⟩ := hw
      simp [priv] at hw'
    have hold : (old f).card = (f.1 ∩ H.Q).card := by
      rw [card_image_of_injective _ Sum.inl_injective]
      refine card_bij (fun q _ => q.1) (fun q hq => ?_) (fun a _ b _ h => Subtype.ext h)
        (fun b hb => ?_)
      · exact mem_inter.2 ⟨(mem_filter.1 hq).2, q.2⟩
      · rw [mem_inter] at hb
        exact ⟨⟨b, hb.2⟩, by simpa using hb.1, rfl⟩
    have hpriv : (priv f).card = (f.1 \ H.Q).card := by
      rw [card_image_of_injective, card_attach]
      intro a b h
      exact eq_of_heq (Sigma.mk.inj_iff.1 (Sum.inr_injective h)).2
    rw [show inc f = old f ∪ priv f from rfl, card_union_of_disjoint hd, hold, hpriv,
      card_inter_add_card_sdiff, H.uniform f.1 f.2]
  have h4 : ∀ w ∈ R, (univ.filter fun f => w ∈ inc f).card = 4 := by
    intro w hw
    obtain ⟨q, _, rfl⟩ := mem_image.1 hw
    have hq := mem_filter.1 q.2
    have hdeg : H.deg q.1 = 4 := le_antisymm (hΔ _ hq.1) hq.2
    rw [← hdeg]
    unfold deg
    refine card_bij (fun f _ => f.1) (fun f hf => ?_) (fun a _ b _ h => Subtype.ext h)
      (fun b hb => ?_)
    · exact mem_filter.2 ⟨f.2, (hinl q f).1 (mem_filter.1 hf).2⟩
    · rw [mem_filter] at hb
      exact ⟨⟨b, hb.1⟩, mem_filter.2 ⟨mem_univ _, (hinl q _).2 hb.2⟩, rfl⟩
  have h1 : ∀ w, w ∉ R → (univ.filter fun f => w ∈ inc f).card = 1 := by
    intro w hw
    rcases w with q | z
    · exact absurd (mem_image_of_mem _ (mem_univ q)) hw
    · have : (univ.filter fun f => (Sum.inr z : W) ∈ inc f) = {z.1} := by
        ext f
        rw [mem_filter, mem_singleton, hinr]
        exact ⟨fun h => h.2.symm, fun h => ⟨mem_univ _, h.symm⟩⟩
      rw [this, card_singleton]
  have hnc : Greedy.NoCycle inc := by
    intro ℓ h2 h10 v e hv he hc
    have old_of : ∀ i < ℓ, ∃ q : ↥H.Q, v i = Sum.inl q := by
      intro i hi
      -- the vertex `v i` lies on two different edges of the cycle
      obtain ⟨j, hj, hji, hjv⟩ : ∃ j < ℓ, j ≠ i ∧ v i ∈ inc (e j) := by
        rcases Nat.eq_zero_or_pos i with h0 | h0
        · refine ⟨ℓ - 1, by omega, by omega, ?_⟩
          have := (hc (ℓ - 1) (by omega)).2
          rwa [Nat.sub_add_cancel (by omega : 1 ≤ ℓ), Nat.mod_self, ← h0] at this
        · refine ⟨i - 1, by omega, by omega, ?_⟩
          have := (hc (i - 1) (by omega)).2
          rwa [Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hi] at this
      have hiv := (hc i hi).1
      rcases hvi : v i with q | z
      · exact ⟨q, rfl⟩
      · rw [hvi, hinr] at hjv hiv
        exact absurd (he hj hi (hjv.symm.trans hiv)) hji
    let g : W → ℕ := Sum.elim (fun q => q.1) (fun _ => 0)
    refine hg ℓ h2 h10 (fun i => g (v i)) (fun i => (e i).1) ?_ ?_ fun i hi => ?_
    · intro a ha b hb hab
      obtain ⟨p, hp⟩ := old_of a ha
      obtain ⟨q, hq⟩ := old_of b hb
      refine hv ha hb ?_
      simp only [g, hp, hq, Sum.elim_inl] at hab ⊢
      rw [Subtype.ext hab]
    · intro a ha b hb hab
      exact he ha hb (Subtype.ext hab)
    · obtain ⟨p, hp⟩ := old_of i hi
      obtain ⟨q, hq⟩ := old_of ((i + 1) % ℓ) (Nat.mod_lt _ (by omega))
      have ha := (hc i hi).1
      have hb := (hc i hi).2
      rw [hp, hinl] at ha
      rw [hq, hinl] at hb
      simp only [g, hp, hq, Sum.elim_inl]
      exact ⟨p.2, (e i).2, ha, hb⟩
  have hR : R.Nonempty := by
    obtain ⟨q, hq⟩ := hQ
    exact ⟨Sum.inl ⟨q, hq⟩, mem_image_of_mem _ (mem_univ _)⟩
  have hRc : R.card = H.Q.card := by
    rw [card_image_of_injective _ Sum.inl_injective, card_univ, Fintype.card_coe]
  obtain ⟨X, hXR, hXc, hind⟩ := Greedy.exists_indep_girth h5 h4 h1 hnc hR
  set Y : Finset ↥H.Q := univ.filter fun q => Sum.inl q ∈ X with hY
  have hYX : Y.image Sum.inl = X := by
    ext w
    constructor
    · intro hw
      obtain ⟨q, hq, rfl⟩ := mem_image.1 hw
      exact (mem_filter.1 hq).2
    · intro hw
      obtain ⟨q, _, rfl⟩ := mem_image.1 (hXR hw)
      exact mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, hw⟩)
  refine ⟨Y.image Subtype.val, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨q, _, rfl⟩ := mem_image.1 hx
    exact q.2
  · rw [card_image_of_injective _ Subtype.val_injective]
    have e1 : X.card = Y.card :=
      (congrArg card hYX).symm.trans (card_image_of_injective _ Sum.inl_injective)
    omega
  · intro x hx y hy hxy hadj
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hx
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    obtain ⟨f, hf, hxf, hyf⟩ := hadj
    refine hind _ (mem_filter.1 hp).2 _ (mem_filter.1 hq).2 ⟨?_, ⟨f, hf⟩, ?_, ?_⟩
    · intro h
      exact hxy (congrArg Subtype.val (Sum.inl_injective h))
    · exact (hinl p ⟨f, hf⟩).2 hxf
    · exact (hinl q ⟨f, hf⟩).2 hyf

theorem GirthQ.delV {H : Hypergraph} (h : H.GirthQ) (v : ℕ) : (H.delV v).GirthQ := by
  intro ℓ h2 h10 x e hx he hc
  refine h ℓ h2 h10 x e hx he fun i hi => ?_
  obtain ⟨hq, hE, ha, hb⟩ := hc i hi
  refine ⟨?_, (mem_filter.1 hE).1, ha, hb⟩
  have hq' := mem_filter.1 hq
  refine mem_filter.2 ⟨mem_of_mem_erase hq'.1, hq'.2.trans ?_⟩
  exact card_le_card (filter_subset_filter _ (filter_subset _ _))

/-- **Theorem C** -/
theorem theoremC_girth (H : Hypergraph) (hg : H.GirthQ) :
    16 * H.τ ≤ 3 * (H.V.card + H.E.card) := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    by_cases hΔ : ∀ v ∈ H.V, H.deg v ≤ 4
    · obtain ⟨X, hXQ, hX, hind⟩ := H.exists_indep_eighth hΔ hg
      have h1 := H.criterion hΔ hXQ hind
      have h2 := H.five_E_le hΔ
      omega
    · push Not at hΔ
      obtain ⟨v, hv, hd⟩ := hΔ
      have hlt : (H.delV v).V.card < H.V.card := card_erase_lt_of_mem hv
      have h1 := ih _ hlt (H.delV v) (hg.delV v) rfl
      have h2 := H.τ_le_delV hv
      have h3 := H.delV_card_E v
      have h4 : (H.delV v).V.card + 1 = H.V.card := card_erase_add_one hv
      omega

end Hypergraph

#print axioms Hypergraph.theoremC_girth
