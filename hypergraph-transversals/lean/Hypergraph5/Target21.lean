import Hypergraph5.UniformBasic
import Hypergraph5.Target15
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Target 21: `θ₃,₇ ≤ 67/294`, conditional on Henning–Yeo (6-uniform) and Füredi
-/

/-- **Henning–Yeo, consequence of their Theorem 9** (not proved here): every 6-uniform hypergraph
with maximum degree at most 3 satisfies `6 τ ≤ n + m`. -/
def HY_Thm9_consequence : Prop :=
  ∀ H : HypergraphK 6, H.maxDeg ≤ 3 → 6 * H.τ ≤ H.V.card + H.E.card

/-- **Füredi's theorem for 3-uniform multi-hypergraphs** (not proved here): there is a matching of
size at least `3/7` times any fractional matching, hence at least `3/7` of the fractional matching
number. The hyperedges are `t i`, indexed by a finite type, so repetitions are allowed. -/
def Furedi : Prop :=
  ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (t : ι → Finset (Finset ℕ)),
    (∀ i, (t i).card = 3) → ∀ w : ι → ℚ, (∀ i, 0 ≤ w i) →
      (∀ v, ∑ i ∈ Finset.univ.filter (fun i => v ∈ t i), w i ≤ 1) →
      ∃ M : Finset ι, (M : Set ι).PairwiseDisjoint t ∧ 3 * ∑ i, w i ≤ 7 * (M.card : ℚ)

namespace HypergraphK

open Finset

/-- **Target 21** -/
theorem theta37_bound (hHY : HY_Thm9_consequence) (hF : Furedi) (H : HypergraphK 7)
    (hreg : H.IsRegular 3) : 294 * H.τ ≤ 67 * H.V.card := by
  have hm : 3 * H.V.card = 7 * H.E.card := by
    have h1 : ∑ v ∈ H.V, H.deg v = ∑ e ∈ H.E, e.card := by
      unfold deg
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
        (s := H.V) (t := H.E)).trans (sum_congr rfl fun e he => ?_)
      rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.2 (H.subset e he)]
    rw [sum_congr rfl hreg, sum_congr rfl H.uniform, sum_const, sum_const] at h1
    simp only [smul_eq_mul] at h1
    omega
  obtain ⟨M, hM, hbig⟩ := hF H.V (fun v => H.E.filter fun e => (v : ℕ) ∈ e)
    (fun v => hreg v v.2) (fun _ => 1 / 7) (fun _ => by norm_num) (fun e => by
      rw [sum_const, nsmul_eq_mul]
      have h : (univ.filter fun i : H.V => e ∈ H.E.filter fun f => (i : ℕ) ∈ f).card ≤ 7 := by
        by_cases he : e ∈ H.E
        · refine le_trans ?_ (H.uniform e he).le
          refine card_le_card_of_injOn (fun i => (i : ℕ)) (fun i hi => ?_)
            Subtype.val_injective.injOn
          exact (mem_filter.1 (mem_filter.1 hi).2).2
        · rw [filter_eq_empty_iff.2 fun i _ h => he (mem_filter.1 h).1]
          simp
      have : ((univ.filter fun i : H.V => e ∈ H.E.filter fun f => (i : ℕ) ∈ f).card : ℚ) ≤ 7 := by
        exact_mod_cast h
      linarith)
  set X := M.image Subtype.val with hX
  have hXc : X.card = M.card := card_image_of_injective _ Subtype.val_injective
  have hXV : X ⊆ H.V := by
    intro x hx
    obtain ⟨a, _, rfl⟩ := mem_image.1 hx; exact a.2
  have h49 : 3 * H.V.card ≤ 49 * X.card := by
    rw [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul] at hbig
    have : (3 : ℚ) * H.V.card ≤ 49 * M.card := by linarith
    rw [hXc]; exact_mod_cast this
  have hone : ∀ e ∈ H.E, (e ∩ X).card ≤ 1 := by
    intro e he
    refine card_le_one.2 fun a ha b hb => ?_
    obtain ⟨hae, haX⟩ := mem_inter.1 ha
    obtain ⟨hbe, hbX⟩ := mem_inter.1 hb
    obtain ⟨a', ha', rfl⟩ := mem_image.1 haX
    obtain ⟨b', hb', rfl⟩ := mem_image.1 hbX
    by_contra h
    exact disjoint_left.1 (hM ha' hb' fun hab => h (hab ▸ rfl)) (mem_filter.2 ⟨he, hae⟩)
      (mem_filter.2 ⟨he, hbe⟩)
  have hshrink : ∀ e ∈ H.E, ∃ f ⊆ e, f.card = 6 ∧ Disjoint f X := by
    intro e he
    have h7 := H.uniform e he
    by_cases h : (e ∩ X).Nonempty
    · obtain ⟨x, hx⟩ := h
      obtain ⟨hxe, hxX⟩ := mem_inter.1 hx
      refine ⟨e.erase x, erase_subset _ _, by rw [card_erase_of_mem hxe, h7], ?_⟩
      refine disjoint_left.2 fun y hy hyX => (mem_erase.1 hy).1 ?_
      exact card_le_one.1 (hone e he) y (mem_inter.2 ⟨(mem_erase.1 hy).2, hyX⟩) x hx
    · obtain ⟨x, hxe⟩ := card_pos.1 (show 0 < e.card by omega)
      refine ⟨e.erase x, erase_subset _ _, by rw [card_erase_of_mem hxe, h7], ?_⟩
      exact disjoint_left.2 fun y hy hyX => h ⟨y, mem_inter.2 ⟨(mem_erase.1 hy).2, hyX⟩⟩
  choose! f hfe hf6 hfX using hshrink
  let H' : HypergraphK 6 :=
    { V := H.V \ X
      E := H.E.image f
      subset := fun g hg x hx => by
        obtain ⟨e, he, rfl⟩ := mem_image.1 hg
        exact mem_sdiff.2 ⟨H.subset e he (hfe e he hx), disjoint_left.1 (hfX e he) hx⟩
      uniform := fun g hg => by
        obtain ⟨e, he, rfl⟩ := mem_image.1 hg
        exact hf6 e he }
  have hΔ : H'.maxDeg ≤ 3 := by
    refine Finset.sup_le fun v hv => ?_
    have h1 : H'.E.filter (fun g => v ∈ g) ⊆ (H.E.filter fun e => v ∈ e).image f := by
      intro g hg
      obtain ⟨hg, hvg⟩ := mem_filter.1 hg
      obtain ⟨e, he, rfl⟩ := mem_image.1 hg
      exact mem_image_of_mem _ (mem_filter.2 ⟨he, hfe e he hvg⟩)
    exact ((card_le_card h1).trans card_image_le).trans (hreg v (mem_sdiff.1 hv).1).le
  have h1 := hHY H' hΔ
  have h2 : H'.V.card + X.card = H.V.card := card_sdiff_add_card_eq_card hXV
  have h3 : H'.E.card ≤ H.E.card := card_image_le
  have h4 : H.τ ≤ H'.τ := by
    obtain ⟨T, hT, hc⟩ := H'.exists_minT
    refine hc ▸ τ_le ⟨hT.1.trans sdiff_subset, fun e he => ?_⟩
    exact (hT.2 (f e) (mem_image_of_mem _ he)).mono (inter_subset_inter_right (hfe e he))
  omega

/-- the ratios `τ / n` of the nonempty 3-regular 7-uniform hypergraphs -/
def ratios37 : Set ℝ :=
  {r | ∃ H : HypergraphK 7, H.V.Nonempty ∧ H.IsRegular 3 ∧ r = H.τ / H.V.card}

theorem sharp37 : ∃ H : HypergraphK 7, H.V.card = 14 ∧ H.IsRegular 3 ∧ H.τ = 3 :=
  ⟨Fodd 1, Fodd_card_V 1, Fodd_regular 1, Fodd_one_τ⟩

theorem bddAbove_ratios37 : BddAbove ratios37 := by
  refine ⟨1, fun r ⟨H, hV, _, hr⟩ => ?_⟩
  have h : H.τ ≤ H.V.card := by
    unfold τ
    exact Finset.min'_le _ _ (mem_insert_self _ _)
  rw [hr, div_le_one (by exact_mod_cast card_pos.2 hV)]
  exact_mod_cast h

/-- the lower bound `θ₃,₇ ≥ 3/14` (unconditional) -/
theorem theta37_ge : (3 : ℝ) / 14 ≤ sSup ratios37 := by
  obtain ⟨H, hV, hreg, hτ⟩ := sharp37
  refine le_csSup bddAbove_ratios37 ⟨H, card_pos.1 (by omega), hreg, ?_⟩
  rw [hτ, hV]; norm_num

/-- `θ₃,₇ ≤ 67/294` (conditional) -/
theorem theta37_le (hHY : HY_Thm9_consequence) (hF : Furedi) : sSup ratios37 ≤ 67 / 294 := by
  obtain ⟨H, hV, hreg, _⟩ := sharp37
  refine csSup_le ⟨_, H, card_pos.1 (by omega), hreg, rfl⟩ fun r ⟨G, hG, hGr, hr⟩ => ?_
  have h := theta37_bound hHY hF G hGr
  rw [hr, div_le_div_iff₀ (by exact_mod_cast card_pos.2 hG) (by norm_num)]
  have : ((294 * G.τ : ℕ) : ℝ) ≤ ((67 * G.V.card : ℕ) : ℝ) := by exact_mod_cast h
  push_cast at this
  linarith

end HypergraphK
