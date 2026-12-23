import CliqueFactors.Final
import Mathlib.Tactic.FinCases
import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.BigOperators.Fin

/-!
# Target 4: sharpness of `d₁ ≥ 2m + 1` for `r = 4`

Parts `0 = A`, `1 = B`, `2 = C₁`, `3 = C₂` of sizes `1, 2m − 1, m, m` (`C₀` is empty).
-/

namespace CliqueFactors

open Finset
open scoped Classical

/-- the part sizes -/
def size (m : ℕ) : Fin 4 → ℕ := ![1, 2 * m - 1, m, m]

abbrev SharpV (m : ℕ) := Σ p : Fin 4, Fin (size m p)

/-- which pairs of parts are joined: `B` inside itself, and all pairs of distinct parts but `A B` -/
def joined (p q : Fin 4) : Prop := if p = q then p = 1 else p.val + q.val ≠ 1

instance : DecidableRel joined := fun p q => by unfold joined; infer_instance

theorem joined_symm (p q : Fin 4) : joined p q → joined q p := by
  revert p q; decide

/-- the construction -/
def sharpGraph (m : ℕ) : SimpleGraph (SharpV m) where
  Adj u v := u ≠ v ∧ joined u.1 v.1
  symm := ⟨fun _ _ h => ⟨h.1.symm, joined_symm _ _ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (m : ℕ) : DecidableRel (sharpGraph m).Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧ joined u.1 v.1))

theorem card_sharpV (m : ℕ) (hm : 1 ≤ m) : Fintype.card (SharpV m) = 4 * m := by
  rw [Fintype.card_sigma]
  simp only [Fin.sum_univ_four, Fintype.card_fin]
  simp [size]
  omega

theorem degree_formula (m : ℕ) (v : SharpV m) :
    (sharpGraph m).degree v + (if v.1 = 1 then 1 else 0)
      = ∑ q, if joined v.1 q then size m q else 0 := by
  have h1 : (univ.filter fun u : SharpV m => joined v.1 u.1).card
      = ∑ q, if joined v.1 q then size m q else 0 := by
    rw [card_filter, Fintype.sum_sigma]
    refine sum_congr rfl fun q _ => ?_
    split_ifs <;> simp [*]
  have h2 : (sharpGraph m).neighborFinset v
      = (univ.filter fun u : SharpV m => joined v.1 u.1).erase v := by
    ext u
    rw [SimpleGraph.mem_neighborFinset, mem_erase, mem_filter]
    exact ⟨fun h => ⟨h.1.symm, mem_univ _, h.2⟩, fun h => ⟨h.1.symm, h.2.2⟩⟩
  have hself : joined v.1 v.1 ↔ v.1 = 1 := by simp [joined]
  rw [← (sharpGraph m).card_neighborFinset_eq_degree, h2, ← h1]
  by_cases h : v.1 = 1
  · have hv : v ∈ univ.filter (fun u : SharpV m => joined v.1 u.1) :=
      mem_filter.2 ⟨mem_univ _, hself.2 h⟩
    rw [if_pos h, card_erase_add_one hv]
  · have hv : v ∉ univ.filter (fun u : SharpV m => joined v.1 u.1) := fun hv =>
      h (hself.1 (mem_filter.1 hv).2)
    rw [if_neg h, add_zero, erase_eq_of_notMem hv]

/-- the vertex of `A` has degree `2m` -/
theorem sharp_degree_A (m : ℕ) (v : SharpV m) (hv : v.1 = 0) : (sharpGraph m).degree v = 2 * m := by
  have h := degree_formula m v
  rw [hv] at h
  simp [Fin.sum_univ_four, joined, size] at h
  omega

/-- for `m ≥ 2` every other vertex has degree at least `3m` -/
theorem sharp_degree_other (m : ℕ) (hm : 2 ≤ m) (v : SharpV m) (hv : v.1 ≠ 0) :
    3 * m ≤ (sharpGraph m).degree v := by
  have h := degree_formula m v
  obtain ⟨p, i⟩ := v
  fin_cases p
  · exact absurd rfl hv
  all_goals
    simp [Fin.sum_univ_four, joined, size] at h ⊢
    omega

/-- the graph has no `K₄`-factor, for every `m ≥ 1` -/
theorem sharp_no_factor (m : ℕ) (hm : 1 ≤ m) : ¬ HasCliqueFactor (sharpGraph m) 4 := by
  rintro ⟨P, hP, _, hU⟩
  letI : DecidableEq (SharpV m) := Classical.decEq _
  set a : SharpV m := ⟨0, ⟨0, by simp [size]⟩⟩ with ha
  have : a ∈ (univ : Finset (SharpV m)) := mem_univ _
  rw [← hU] at this
  obtain ⟨s, hs, has⟩ := mem_biUnion.1 this
  change a ∈ s at has
  obtain ⟨hcl, hcard⟩ := hP s hs
  have h3 : (s.erase a).card = 3 := by
    rw [card_erase_of_mem has, hcard]
  have h2 : (s.erase a).card ≤ ({2, 3} : Finset (Fin 4)).card := by
    refine card_le_card_of_injOn Sigma.fst (fun u hu => ?_) fun u hu w hw e => ?_
    · obtain ⟨hua, hus⟩ := mem_erase.1 (mem_coe.1 hu)
      have hj : joined 0 u.1 := (hcl has hus hua.symm).2
      have : ∀ q : Fin 4, joined 0 q → q ∈ ({2, 3} : Finset (Fin 4)) := by decide
      exact mem_coe.2 (this _ hj)
    · obtain ⟨hua, hus⟩ := mem_erase.1 (mem_coe.1 hu)
      obtain ⟨_, hws⟩ := mem_erase.1 (mem_coe.1 hw)
      by_contra hne
      have hj : joined u.1 w.1 := (hcl hus hws hne).2
      rw [← e] at hj
      have h1 : u.1 = 1 := by simpa [joined] using hj
      have h0 : joined 0 u.1 := (hcl has hus hua.symm).2
      rw [h1] at h0
      exact absurd h0 (by decide)
  have : ({2, 3} : Finset (Fin 4)).card = 2 := by decide
  omega

/-- at `m = 1` the claim "every other degree is at least `3m`" is **false**: the `B` vertex has
degree `2` -/
theorem sharp_degree_B_one (v : SharpV 1) (hv : v.1 = 1) : (sharpGraph 1).degree v = 2 := by
  have h := degree_formula 1 v
  rw [hv] at h
  simp [Fin.sum_univ_four, joined, size] at h
  omega

/-- **Target 4** for `m ≥ 2`: `4m` vertices, one of degree `2m`, all others of degree at least
`3m`, and no `K₄`-factor -/
theorem sharpness (m : ℕ) (hm : 2 ≤ m) :
    Fintype.card (SharpV m) = 4 * m ∧
      (∃ a : SharpV m, (sharpGraph m).degree a = 2 * m ∧
        ∀ v, v ≠ a → 3 * m ≤ (sharpGraph m).degree v) ∧
      ¬ HasCliqueFactor (sharpGraph m) 4 := by
  refine ⟨card_sharpV m (by omega), ⟨⟨0, ⟨0, by simp [size]⟩⟩, sharp_degree_A m _ rfl,
    fun v hv => sharp_degree_other m hm v fun h => hv ?_⟩, sharp_no_factor m (by omega)⟩
  obtain ⟨p, i⟩ := v
  obtain rfl : p = 0 := h
  have : Subsingleton (Fin (size m 0)) := by
    change Subsingleton (Fin 1)
    infer_instance
  rw [Subsingleton.elim i ⟨0, by simp [size]⟩]

/-- at `m = 1` the bound *can* be lowered: on four vertices `d₁ ≥ 2`, `d₂ ≥ 3` forces `K₄` -/
theorem m_one_factor (G : SimpleGraph (Fin 4)) [DecidableRel G.Adj] (v0 : Fin 4)
    (h : ∀ v, v ≠ v0 → 3 ≤ G.degree v) : HasCliqueFactor G 4 := by
  letI : DecidableEq (Fin 4) := Classical.decEq _
  have all : ∀ u, u ≠ v0 → ∀ w, u ≠ w → G.Adj u w := by
    intro u hu w huw
    have hsub : G.neighborFinset u ⊆ univ.erase u := fun x hx =>
      mem_erase.2 ⟨((G.mem_neighborFinset u x).1 hx).ne', mem_univ _⟩
    have he : G.neighborFinset u = univ.erase u := by
      refine eq_of_subset_of_card_le hsub ?_
      rw [G.card_neighborFinset_eq_degree, card_erase_of_mem (mem_univ _), card_univ,
        Fintype.card_fin]
      exact h u hu
    exact (G.mem_neighborFinset u w).1 (he ▸ mem_erase.2 ⟨huw.symm, mem_univ _⟩)
  refine ⟨{univ}, fun s hs => ?_, ?_, ?_⟩
  · rw [mem_singleton.1 hs]
    refine ⟨fun a _ b _ hab => ?_, by rw [card_univ, Fintype.card_fin]⟩
    by_cases ha : a = v0
    · exact (all b (fun e => hab (ha.trans e.symm)) a hab.symm).symm
    · exact all a ha b hab
  · rw [coe_singleton]; exact Set.pairwiseDisjoint_singleton _ _
  · rw [singleton_biUnion]; rfl

end CliqueFactors
