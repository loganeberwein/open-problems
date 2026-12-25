import Hypergraph5.Indep4

/-!
# Theorems with an unproved hypothesis

Nothing in this file is imported by the main build, and nothing in it is a published result.
Each theorem assumes `NoTwelve` (defined in `Indep4.lean`). Build it with
`lake build Hypergraph5.Conditional`.
-/

namespace Hypergraph

open Finset

variable (H : Hypergraph)

/-- in a minimal counterexample no set is reducible, so `Q` has no 12 pairwise adjacent vertices -/
theorem clique_le_eleven (h12 : NoTwelve) (hΔ : ∀ v ∈ H.V, H.deg v ≤ 4)
    (hred : ∀ S ⊆ H.V, S.Nonempty →
      15 * (S.card + (H.lost S).card) + 17 * (H.hit S).card < 84 * S.card)
    (P : Finset ℕ) (hP : P ⊆ H.Q) (hadj : ∀ x ∈ P, ∀ y ∈ P, x ≠ y → H.Adj x y) :
    P.card ≤ 11 := by
  by_contra hc
  obtain ⟨C, hCP, hC⟩ := exists_subset_card_eq (show 12 ≤ P.card by omega)
  have hCQ : C ⊆ H.Q := hCP.trans hP
  have hCV : C ⊆ H.V := hCQ.trans (filter_subset _ _)
  obtain ⟨f, hf⟩ := Countable.exists_injective_nat (Finset ℕ)
  set A : ℕ → Finset ℕ := fun x => (H.E.filter fun e => x ∈ e).image f with hA
  have hmemA : ∀ x e, e ∈ H.E → (f e ∈ A x ↔ x ∈ e) := by
    intro x e he
    simp only [hA, mem_image, mem_filter]
    constructor
    · rintro ⟨e', ⟨_, hx⟩, h⟩
      exact hf h ▸ hx
    · exact fun hx => ⟨e, ⟨he, hx⟩, rfl⟩
  have hAcard : ∀ x ∈ C, (A x).card = 4 := by
    intro x hx
    rw [hA]
    simp only
    rw [card_image_of_injective _ hf]
    have h1 := hΔ x (hCV hx)
    have h2 := (mem_filter.1 (hCQ hx)).2
    unfold deg at h1 h2
    omega
  -- no twins
  have hinj : Set.InjOn A C := by
    intro x hx y hy hxy
    by_contra hne
    have hyl : y ∈ H.lost {x} := by
      refine mem_filter.2 ⟨mem_sdiff.2 ⟨hCV hy, by simpa using Ne.symm hne⟩, fun e he hye => ?_⟩
      have : x ∈ e := (hmemA x e he).1 (hxy ▸ (hmemA y e he).2 hye)
      exact ⟨x, mem_inter.2 ⟨this, mem_singleton_self _⟩⟩
    have hhit : H.hit {x} = H.E.filter fun e => x ∈ e := by
      refine filter_congr fun e _ => ?_
      simp [Finset.Nonempty]
    have h := hred {x} (by simpa using hCV hx) (singleton_nonempty _)
    have h1 := card_pos.2 ⟨y, hyl⟩
    have h4 : (H.hit {x}).card = 4 := by
      rw [hhit, ← card_image_of_injective _ hf]
      exact hAcard x hx
    rw [card_singleton, h4] at h
    omega
  set F := C.image A with hF
  have hFc : F.card = 12 := by rw [hF, card_image_of_injOn hinj, hC]
  have hF4 : ∀ B ∈ F, B.card = 4 := by
    intro B hB
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    exact hAcard x hx
  have hFi : ∀ B ∈ F, ∀ B' ∈ F, (B ∩ B').Nonempty := by
    intro B hB B' hB'
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hB
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hB'
    by_cases hxy : x = y
    · rw [hxy, inter_self, ← card_pos, hAcard y hy]; omega
    obtain ⟨e, he, hxe, hye⟩ := hadj x (hCP hx) y (hCP hy) hxy
    exact ⟨f e, mem_inter.2 ⟨(hmemA x e he).2 hxe, (hmemA y e he).2 hye⟩⟩
  have hFd : ∀ p, (F.filter fun B => p ∈ B).card ≤ 5 := by
    intro p
    by_cases hp : ∃ e ∈ H.E, f e = p
    · obtain ⟨e, he, rfl⟩ := hp
      have hsub : (F.filter fun B => f e ∈ B) ⊆ e.image A := by
        intro B hB
        obtain ⟨hBF, hp⟩ := mem_filter.1 hB
        obtain ⟨x, _, rfl⟩ := mem_image.1 hBF
        exact mem_image_of_mem _ ((hmemA x e he).1 hp)
      exact (card_le_card hsub).trans (card_image_le.trans (H.uniform e he).le)
    · have : (F.filter fun B => p ∈ B) = ∅ := by
        refine filter_eq_empty_iff.2 fun B hB hpB => hp ?_
        obtain ⟨x, _, rfl⟩ := mem_image.1 hB
        obtain ⟨e, he, h⟩ := mem_image.1 hpB
        exact ⟨e, (mem_filter.1 he).1, h⟩
      simp [this]
  obtain ⟨S', hS', hne, h4, hbad⟩ := h12 F hFc hF4 hFi hFd
  set S := C.filter fun x => A x ∈ S' with hS
  have himg : S.image A = S' := by
    ext B
    simp only [hS, mem_image, mem_filter]
    constructor
    · rintro ⟨x, ⟨_, h⟩, rfl⟩; exact h
    · intro hB
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (hS' hB)
      exact ⟨x, ⟨hx, hB⟩, rfl⟩
  have hSC : S ⊆ C := filter_subset _ _
  have hScard : S.card = S'.card := by
    rw [← himg, card_image_of_injOn (hinj.mono (by exact_mod_cast hSC))]
  have hU : S'.biUnion id = (H.hit S).image f := by
    ext p
    simp only [← himg, mem_biUnion, mem_image, id]
    constructor
    · rintro ⟨B, ⟨x, hx, rfl⟩, hp⟩
      obtain ⟨e, he, rfl⟩ := mem_image.1 hp
      rw [mem_filter] at he
      exact ⟨e, mem_filter.2 ⟨he.1, x, mem_inter.2 ⟨he.2, hx⟩⟩, rfl⟩
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, x, hx⟩ := mem_filter.1 he
      rw [mem_inter] at hx
      exact ⟨A x, ⟨x, hx.2, rfl⟩, (hmemA x e he).2 hx.1⟩
  have hin : (F.filter fun B => B ⊆ S'.biUnion id).card ≤ S.card + (H.lost S).card := by
    have hsub : (F.filter fun B => B ⊆ S'.biUnion id) ⊆ (S ∪ H.lost S).image A := by
      intro B hB
      obtain ⟨hBF, hsub⟩ := mem_filter.1 hB
      obtain ⟨x, hx, rfl⟩ := mem_image.1 hBF
      refine mem_image_of_mem _ (mem_union.2 ?_)
      by_cases hxS : x ∈ S
      · exact Or.inl hxS
      refine Or.inr (mem_filter.2 ⟨mem_sdiff.2 ⟨hCV hx, hxS⟩, fun e he hxe => ?_⟩)
      have := hsub ((hmemA x e he).2 hxe)
      rw [hU, mem_image] at this
      obtain ⟨e', he', h⟩ := this
      exact hf h ▸ (mem_filter.1 he').2
    exact (card_le_card hsub).trans (card_image_le.trans (card_union_le _ _))
  have hSne : S.Nonempty := by
    rw [← card_pos, hScard]; exact card_pos.2 hne
  have h := hred S (hSC.trans hCV) hSne
  rw [hU] at hbad hin
  rw [card_image_of_injective _ hf] at hbad
  omega

/-- **Theorem A**, from the finite statement `NoTwelve` -/
theorem theoremA (h12 : NoTwelve) (H : Hypergraph) :
    84 * H.τ ≤ 15 * H.V.card + 17 * H.E.card := by
  induction hn : H.V.card + H.E.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    by_contra hbad
    have hred : ∀ S ⊆ H.V, S.Nonempty →
        15 * (S.card + (H.lost S).card) + 17 * (H.hit S).card < 84 * S.card := by
      intro S hS hne
      by_contra h
      have h1 := H.cut_card_V hS
      have h2 := H.cut_card_E S
      have h3 := H.τ_le_cut hS
      have := card_pos.2 hne
      have h4 := ih _ (show (H.cut S).V.card + (H.cut S).E.card < n by omega) (H.cut S) rfl
      omega
    have hΔ : ∀ v ∈ H.V, H.deg v ≤ 4 := by
      intro v hv
      by_contra h
      have hhit : H.hit {v} = H.E.filter fun e => v ∈ e :=
        filter_congr fun e _ => by simp [Finset.Nonempty]
      have := hred {v} (by simpa using hv) (singleton_nonempty _)
      rw [card_singleton, hhit] at this
      unfold deg at h
      omega
    obtain ⟨X, hXQ, hind, hX⟩ := H.exists_indep_Q hΔ 11 (by omega)
      (H.clique_le_eleven h12 hΔ hred)
    have h1 := H.criterion hΔ hXQ hind
    have h2 := H.five_E_le hΔ
    omega

/-! ## Corollaries -/

/-- `τ ≤ 143 (n + m) / 756` -/
theorem fiveUniform_143 (h12 : NoTwelve) (H : Hypergraph) :
    756 * H.τ ≤ 143 * (H.V.card + H.E.card) := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    by_cases hΔ : ∀ v ∈ H.V, H.deg v ≤ 4
    · have h1 := theoremA h12 H
      have h2 : ∑ v ∈ H.V, H.deg v ≤ ∑ _v ∈ H.V, 4 := sum_le_sum hΔ
      rw [sum_deg, sum_const, smul_eq_mul] at h2
      omega
    · push Not at hΔ
      obtain ⟨v, hv, hd⟩ := hΔ
      have hlt : (H.delV v).V.card < H.V.card := card_erase_lt_of_mem hv
      have h1 := ih _ hlt (H.delV v) rfl
      have h2 := H.τ_le_delV hv
      have h3 := H.delV_card_E v
      have h4 : (H.delV v).V.card + 1 = H.V.card := card_erase_add_one hv
      omega

/-- 4-regular: `τ ≤ 143 n / 420` -/
theorem fourRegular_143 (h12 : NoTwelve) (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    420 * H.τ ≤ 143 * H.V.card := by
  have h1 := theoremA h12 H
  have h2 : ∑ v ∈ H.V, H.deg v = ∑ _v ∈ H.V, 4 := sum_congr rfl h4
  rw [sum_deg, sum_const, smul_eq_mul] at h2
  omega

end Hypergraph
