import Hypergraph5.UniformBasic

/-!
# Target 22: a 6-uniform hypergraph with `Δ = 3` and `8 τ = n + 2 m + 1`
-/

namespace HypergraphK

open Finset

/-- `SB`, on the classes `{0,1,2}`, `{3,4,5}`, `{6,7,8}` -/
def SB : HypergraphK 6 where
  V := range 9
  E := {{0, 1, 2, 3, 4, 5}, {0, 1, 2, 6, 7, 8}, {3, 4, 5, 6, 7, 8}}
  subset := by decide
  uniform := by decide

theorem SB_regular : SB.IsRegular 2 := by
  unfold IsRegular; decide +kernel

theorem SB_transversal : SB.IsTransversal {0, 3} := by decide +kernel

theorem SB_two {T : Finset ℕ} (hT : ∀ e ∈ SB.E, (e ∩ T).Nonempty) : 2 ≤ T.card := by
  by_contra h
  have h1 : ∀ x ∈ range 9, ∃ e ∈ SB.E, x ∉ e := by decide +kernel
  have h0 : (0 : ℕ) ∈ range 9 := by decide
  obtain ⟨e, he, _⟩ := h1 0 h0
  obtain ⟨x, hx⟩ := hT e he
  have hxT := (mem_inter.1 hx).2
  obtain ⟨f, hf, hxf⟩ := h1 x (mem_range.2 (by
    have := SB.subset e he (mem_inter.1 hx).1
    exact mem_range.1 this))
  obtain ⟨y, hy⟩ := hT f hf
  obtain ⟨hyf, hyT⟩ := mem_inter.1 hy
  have : x = y := card_le_one.1 (by omega) x hxT y hyT
  exact hxf (this ▸ hyf)

theorem SB_τ : SB.τ = 2 := by
  refine le_antisymm (τ_le SB_transversal) (le_τ fun T hT => SB_two hT.2)

/-- three copies of `SB` and one more edge -/
def T27 : HypergraphK 6 where
  V := range 27
  E := {{0, 1, 2, 3, 4, 5}, {0, 1, 2, 6, 7, 8}, {3, 4, 5, 6, 7, 8},
    {9, 10, 11, 12, 13, 14}, {9, 10, 11, 15, 16, 17}, {12, 13, 14, 15, 16, 17},
    {18, 19, 20, 21, 22, 23}, {18, 19, 20, 24, 25, 26}, {21, 22, 23, 24, 25, 26},
    {0, 3, 9, 12, 18, 21}}
  subset := by decide
  uniform := by decide

theorem T27_cards : T27.V.card = 27 ∧ T27.E.card = 10 := by decide +kernel

theorem T27_maxDeg : T27.maxDeg = 3 := by decide +kernel

theorem T27_transversal : T27.IsTransversal {0, 3, 9, 12, 18, 21} := by decide +kernel

/-- a transversal meets the copy of `SB` shifted by `s` in at least two vertices -/
theorem copy_two {T : Finset ℕ} (s : ℕ)
    (h : ∀ e ∈ SB.E, ((e.image (· + s)) ∩ T).Nonempty) : 2 ≤ (T ∩ (range 9).image (· + s)).card := by
  have h1 : 2 ≤ ((range 9).filter fun x => x + s ∈ T).card := by
    refine SB_two fun e he => ?_
    obtain ⟨y, hy⟩ := h e he
    obtain ⟨hye, hyT⟩ := mem_inter.1 hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hye
    exact ⟨x, mem_inter.2 ⟨hx, mem_filter.2 ⟨SB.subset e he hx, hyT⟩⟩⟩
  refine h1.trans (card_le_card_of_injOn (· + s) (fun x hx => ?_)
    (fun a _ b _ h => Nat.add_right_cancel h))
  obtain ⟨hx9, hxT⟩ := mem_filter.1 hx
  exact mem_inter.2 ⟨hxT, mem_image_of_mem _ hx9⟩

theorem T27_τ : T27.τ = 6 := by
  have hup : T27.τ ≤ 6 := (τ_le T27_transversal).trans (by decide)
  refine le_antisymm hup (le_τ fun T hT => ?_)
  have hc : ∀ s ∈ ({0, 9, 18} : Finset ℕ), ∀ e ∈ SB.E, e.image (· + s) ∈ T27.E := by
    decide +kernel
  have h : ∀ s ∈ ({0, 9, 18} : Finset ℕ), 2 ≤ (T ∩ (range 9).image (· + s)).card :=
    fun s hs => copy_two s fun e he => hT.2 _ (hc s hs e he)
  have hd : (({0, 9, 18} : Finset ℕ) : Set ℕ).PairwiseDisjoint
      fun s => T ∩ (range 9).image (· + s) := by
    have h' : ∀ a ∈ ({0, 9, 18} : Finset ℕ), ∀ b ∈ ({0, 9, 18} : Finset ℕ), a ≠ b →
        Disjoint ((range 9).image (· + a)) ((range 9).image (· + b)) := by decide +kernel
    intro a ha b hb hab
    exact (h' a ha b hb hab).mono inter_subset_right inter_subset_right
  have h1 := card_nsmul_le_sum ({0, 9, 18} : Finset ℕ) _ 2 h
  rw [← card_biUnion hd] at h1
  have h2 : (({0, 9, 18} : Finset ℕ).biUnion fun s => T ∩ (range 9).image (· + s)).card ≤ T.card :=
    card_le_card (biUnion_subset.2 fun _ _ => inter_subset_left)
  exact le_trans (by decide) (h1.trans h2)

/-- **Target 22**: `8 τ = n + 2 m + 1`, so `8 τ ≤ n + 2 m` fails, while `6 τ ≤ n + m` holds -/
theorem T27_obstruction :
    T27.maxDeg = 3 ∧ 8 * T27.τ = T27.V.card + 2 * T27.E.card + 1 ∧
      ¬ 8 * T27.τ ≤ T27.V.card + 2 * T27.E.card ∧ 6 * T27.τ ≤ T27.V.card + T27.E.card := by
  rw [T27_τ, T27_cards.1, T27_cards.2]
  exact ⟨T27_maxDeg, by omega, by omega, by omega⟩

end HypergraphK
