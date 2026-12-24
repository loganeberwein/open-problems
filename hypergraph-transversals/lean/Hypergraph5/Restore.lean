import Hypergraph5.Shannon
import Hypergraph5.UniformBasic
import Hypergraph5.Target21

/-!
# Chvátal–McDiarmid at `k = 7`, `Δ ≤ 3`, and sharpness of Conjecture 13 for every `k ≥ 2`
-/

namespace HypergraphK

open Finset

/-- at maximum degree `2` a matching of the dual multigraph, found by Shannon's theorem,
gives `10 τ ≤ n + 3 m` -/
theorem cm7_low (H : HypergraphK 7) (h2 : ∀ v ∈ H.V, H.deg v ≤ 2) :
    10 * H.τ ≤ H.V.card + 3 * H.E.card := by
  set ends : ℕ → Finset (Finset ℕ) := fun v => H.E.filter fun e => v ∈ e with hends
  set X := H.V.filter fun v => H.deg v = 2 with hX
  have hX2 : ∀ v ∈ X, (ends v).card = 2 := fun v hv => (mem_filter.1 hv).2
  have hΔ : ∀ e : Finset ℕ, (X.filter fun v => e ∈ ends v).card ≤ 7 := by
    intro e
    by_cases he : e ∈ H.E
    · refine le_trans (card_le_card (t := e) fun v hv => ?_) (H.uniform e he).le
      exact (mem_filter.1 (mem_filter.1 hv).2).2
    · rw [filter_eq_empty_iff.2 fun v _ h => he (mem_filter.1 h).1]; simp
  obtain ⟨c, hc, hp⟩ := Shannon.shannon (ends := ends) 7 X hX2 hΔ
  have hsum : X.card = ∑ a ∈ range 10, (X.filter fun v => c v = a).card :=
    card_eq_sum_card_fiberwise fun v hv => mem_range.2 (by have := hc v hv; omega)
  obtain ⟨a, _, hmax⟩ := exists_max_image (range 10) (fun a => (X.filter fun v => c v = a).card)
    ⟨0, by simp⟩
  set M := X.filter fun v => c v = a with hM
  have hXM : X.card ≤ 10 * M.card := by
    rw [hsum]
    exact le_trans (sum_le_card_nsmul _ _ _ hmax) (by simp)
  have hdisj : (M : Set ℕ).PairwiseDisjoint ends := by
    intro u hu w hw huw
    rw [Function.onFun, disjoint_left]
    intro e heu hew
    rw [mem_coe, hM, mem_filter] at hu hw
    exact hp u hu.1 w hw.1 huw e heu hew (hu.2.trans hw.2.symm)
  have hcov : (M.biUnion ends).card = 2 * M.card := by
    rw [card_biUnion hdisj, sum_congr rfl fun v hv => hX2 v (mem_filter.1 hv).1, sum_const,
      smul_eq_mul, mul_comm]
  have hsubE : M.biUnion ends ⊆ H.E := biUnion_subset.2 fun v _ => filter_subset _ _
  have hle : 2 * M.card ≤ H.E.card := hcov ▸ card_le_card hsubE
  -- a transversal: `M` and one vertex of every edge that `M` misses
  set R := H.E \ M.biUnion ends with hR
  have hne : ∀ e ∈ R, e.Nonempty := fun e he => H.edge_nonempty (mem_sdiff.1 he).1
  set pick : Finset ℕ → ℕ := fun e => if h : e.Nonempty then e.min' h else 0 with hpick
  have hpm : ∀ e ∈ R, pick e ∈ e := by
    intro e he
    simp only [hpick, dif_pos (hne e he)]
    exact min'_mem _ _
  have hT : H.IsTransversal (M ∪ R.image pick) := by
    refine ⟨union_subset (fun v hv => (mem_filter.1 (mem_filter.1 hv).1).1) ?_, fun e he => ?_⟩
    · intro v hv
      obtain ⟨e, he, rfl⟩ := mem_image.1 hv
      exact H.subset e (mem_sdiff.1 he).1 (hpm e he)
    · by_cases h : e ∈ M.biUnion ends
      · obtain ⟨v, hv, hev⟩ := mem_biUnion.1 h
        exact ⟨v, mem_inter.2 ⟨(mem_filter.1 hev).2, mem_union_left _ hv⟩⟩
      · have hr : e ∈ R := mem_sdiff.2 ⟨he, h⟩
        exact ⟨pick e, mem_inter.2 ⟨hpm e hr, mem_union_right _ (mem_image_of_mem _ hr)⟩⟩
  have hτ : H.τ + M.card ≤ H.E.card := by
    have h1 : H.τ ≤ M.card + R.card :=
      (τ_le hT).trans (le_trans (card_union_le _ _) (Nat.add_le_add_left card_image_le _))
    have h2 : R.card = H.E.card - 2 * M.card := by rw [hR, card_sdiff_of_subset hsubE, hcov]
    omega
  -- incidences
  have hinc : 7 * H.E.card ≤ H.V.card + X.card := by
    have h1 : ∑ v ∈ H.V, H.deg v = 7 * H.E.card := by
      unfold deg
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
        (s := H.V) (t := H.E)).trans (sum_congr rfl fun e he => ?_)
      rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.2 (H.subset e he), H.uniform e he]
    have h3 : ∑ v ∈ H.V, H.deg v ≤ ∑ v ∈ H.V, (1 + if H.deg v = 2 then 1 else 0) := by
      refine sum_le_sum fun v hv => ?_
      have := h2 v hv
      split <;> omega
    rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones, ← card_eq_sum_ones] at h3
    exact h1 ▸ h3
  omega

/-- **Chvátal–McDiarmid** for 7-uniform hypergraphs with `Δ ≤ 3`: `10 τ ≤ n + 3 m` -/
theorem cm7 (H : HypergraphK 7) (h3 : ∀ v ∈ H.V, H.deg v ≤ 3) :
    10 * H.τ ≤ H.V.card + 3 * H.E.card := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ n ih =>
    subst hn
    by_cases h : ∃ v ∈ H.V, H.deg v = 3
    · obtain ⟨v, hv, hd⟩ := h
      have hsub : (H.delV v).E ⊆ H.E := filter_subset _ _
      have h3' : ∀ w ∈ (H.delV v).V, (H.delV v).deg w ≤ 3 := fun w hw =>
        le_trans (card_le_card (filter_subset_filter _ hsub)) (h3 w (mem_of_mem_erase hw))
      have hV : (H.delV v).V.card + 1 = H.V.card := card_erase_add_one hv
      have hE : (H.delV v).E.card + 3 = H.E.card := by
        have := card_filter_add_card_filter_not (s := H.E) (fun e => v ∈ e)
        unfold deg at hd
        change (H.E.filter fun e => v ∉ e).card + 3 = H.E.card
        omega
      have := ih _ (by omega) (H.delV v) h3' rfl
      have := τ_le_delV (H := H) hv
      omega
    · refine cm7_low H fun v hv => ?_
      have := h3 v hv
      have : H.deg v ≠ 3 := fun hd => h ⟨v, hv, hd⟩
      omega

/-- **`θ₃,₇ ≤ 8/35`.** -/
theorem theta37_le_CM : sSup ratios37 ≤ 8 / 35 := by
  obtain ⟨H, hV, hreg, _⟩ := sharp37
  refine csSup_le ⟨_, H, card_pos.1 (by omega), hreg, rfl⟩ fun r ⟨G, hG, hGr, hr⟩ => ?_
  have h := cm7 G fun v hv => (hGr v hv).le
  have h7 : 7 * G.E.card = 3 * G.V.card := by
    have h1 : ∑ v ∈ G.V, G.deg v = 7 * G.E.card := by
      unfold deg
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      refine (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (fun v (e : Finset ℕ) => v ∈ e)
        (s := G.V) (t := G.E)).trans (sum_congr rfl fun e he => ?_)
      rw [bipartiteBelow, filter_mem_eq_inter, inter_eq_right.2 (G.subset e he), G.uniform e he]
    rw [← h1, sum_congr rfl hGr, sum_const, smul_eq_mul, mul_comm]
  have h35 : 35 * G.τ ≤ 8 * G.V.card := by omega
  rw [hr, div_le_div_iff₀ (by exact_mod_cast card_pos.2 hG) (by norm_num)]
  have : ((35 * G.τ : ℕ) : ℝ) ≤ ((8 * G.V.card : ℕ) : ℝ) := by exact_mod_cast h35
  push_cast at this
  linarith

/-! ## blow-ups of `K₄` and `K₄⁽³⁾` -/

theorem card_classes (p : ℕ) (S : Finset ℕ) (hS : S ⊆ range 4) :
    ((range (4 * p)).filter fun v => v % 4 ∈ S).card = S.card * p := by
  have h : ((range (4 * p)).filter fun v => v % 4 ∈ S)
      = (S ×ˢ range p).image fun x => 4 * x.2 + x.1 := by
    ext v
    simp only [mem_filter, mem_range, mem_image, mem_product, Prod.exists]
    constructor
    · rintro ⟨hv, hm⟩
      exact ⟨v % 4, v / 4, ⟨hm, by omega⟩, by omega⟩
    · rintro ⟨a, i, ⟨ha, hi⟩, rfl⟩
      have := mem_range.1 (hS ha)
      refine ⟨by omega, ?_⟩
      rwa [show (4 * i + a) % 4 = a by omega]
  rw [h, card_image_of_injOn, card_product, card_range]
  rintro ⟨a, i⟩ hx ⟨b, j⟩ hy he
  have ha := mem_range.1 (hS (mem_product.1 hx).1)
  have hb := mem_range.1 (hS (mem_product.1 hy).1)
  simp only at he
  exact Prod.ext (by change a = b; omega) (by change i = j; omega)

/-- the edges are the unions of `t` of the four classes -/
def blow (t p : ℕ) : HypergraphK (t * p) where
  V := range (4 * p)
  E := ((range 4).powersetCard t).image fun S => (range (4 * p)).filter fun v => v % 4 ∈ S
  subset e he := by
    obtain ⟨S, _, rfl⟩ := mem_image.1 he
    exact filter_subset _ _
  uniform e he := by
    obtain ⟨S, hS, rfl⟩ := mem_image.1 he
    rw [mem_powersetCard] at hS
    rw [card_classes p S hS.1, hS.2]

theorem blow_regular (t p : ℕ) (ht : t = 2 ∨ t = 3) : (blow t p).IsRegular 3 := by
  intro v hv
  have h4 : v % 4 < 4 := Nat.mod_lt _ (by norm_num)
  unfold deg
  change ((((range 4).powersetCard t).image _).filter _).card = 3
  rw [filter_image, card_image_of_injOn]
  · have e : (((range 4).powersetCard t).filter fun S =>
        v ∈ (range (4 * p)).filter fun w => w % 4 ∈ S)
        = ((range 4).powersetCard t).filter fun S => v % 4 ∈ S := by
      refine filter_congr fun S _ => ?_
      rw [mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨hv, h⟩⟩
    rw [e]
    have key : ∀ a < 4, (((range 4).powersetCard t).filter fun S => a ∈ S).card = 3 := by
      rcases ht with rfl | rfl <;> decide
    exact key _ h4
  · intro S hS T hT h
    have hp : 0 < p := by
      have := mem_range.1 (show v ∈ range (4 * p) from hv); omega
    have sub : ∀ U ∈ ((range 4).powersetCard t).filter (fun U =>
        v ∈ (range (4 * p)).filter fun w => w % 4 ∈ U), U ⊆ range 4 := fun U hU =>
      (mem_powersetCard.1 (mem_filter.1 hU).1).1
    ext a
    constructor <;> intro ha
    · have ha4 := mem_range.1 (sub S hS ha)
      have : a ∈ (range (4 * p)).filter fun w => w % 4 ∈ S :=
        mem_filter.2 ⟨mem_range.2 (by omega), by rwa [Nat.mod_eq_of_lt ha4]⟩
      have e : ((range (4 * p)).filter fun w => w % 4 ∈ S)
          = (range (4 * p)).filter fun w => w % 4 ∈ T := h
      rw [e, mem_filter,
        Nat.mod_eq_of_lt ha4] at this
      exact this.2
    · have ha4 := mem_range.1 (sub T hT ha)
      have : a ∈ (range (4 * p)).filter fun w => w % 4 ∈ T :=
        mem_filter.2 ⟨mem_range.2 (by omega), by rwa [Nat.mod_eq_of_lt ha4]⟩
      have e : ((range (4 * p)).filter fun w => w % 4 ∈ S)
          = (range (4 * p)).filter fun w => w % 4 ∈ T := h
      rw [← e, mem_filter,
        Nat.mod_eq_of_lt ha4] at this
      exact this.2

theorem blow_τ (t p : ℕ) (ht : t = 2 ∨ t = 3) (hp : 0 < p) : (blow t p).τ = 5 - t := by
  have : NeZero (t * p) := ⟨by rcases ht with rfl | rfl <;> omega⟩
  refine le_antisymm ?_ (le_τ fun T hT => ?_)
  · have h : (blow t p).IsTransversal (range (5 - t)) := by
      refine ⟨fun v hv => ?_, fun e he => ?_⟩
      · have := mem_range.1 hv
        exact mem_range.2 (by omega)
      · obtain ⟨S, hS, rfl⟩ := mem_image.1 he
        have key : ∀ S ∈ (range 4).powersetCard t, ∃ a ∈ S, a < 5 - t ∧ a < 4 := by
          rcases ht with rfl | rfl <;> decide
        obtain ⟨a, ha, h5, h4⟩ := key S hS
        refine ⟨a, mem_inter.2 ⟨mem_filter.2 ⟨mem_range.2 (by omega), ?_⟩, mem_range.2 h5⟩⟩
        rwa [Nat.mod_eq_of_lt h4]
    simpa using τ_le h
  · by_contra hlt
    set C := T.image fun v => v % 4 with hC
    have hCs : C ⊆ range 4 := fun a ha => by
      obtain ⟨v, _, rfl⟩ := mem_image.1 ha
      exact mem_range.2 (Nat.mod_lt _ (by norm_num))
    have hCc : C.card ≤ T.card := card_image_le
    have hfree : t ≤ (range 4 \ C).card := by
      rw [card_sdiff_of_subset hCs, card_range]
      rcases ht with rfl | rfl <;> omega
    obtain ⟨S, hS, hSc⟩ := exists_subset_card_eq hfree
    have hmem : ((range (4 * p)).filter fun v => v % 4 ∈ S) ∈ (blow t p).E :=
      mem_image_of_mem _ (mem_powersetCard.2 ⟨hS.trans sdiff_subset, hSc⟩)
    obtain ⟨v, hv⟩ := hT.2 _ hmem
    rw [mem_inter, mem_filter] at hv
    exact (mem_sdiff.1 (hS hv.1.2)).2 (mem_image_of_mem _ hv.2)

/-- **The bound of Conjecture 13 is attained for every `k ≥ 2`**: a 3-regular `k`-uniform
hypergraph with `τ = 3 n / (2 k)`. -/
theorem conjecture13_attained (k : ℕ) (hk : 2 ≤ k) :
    ∃ H : HypergraphK k, H.V.Nonempty ∧ H.IsRegular 3 ∧ 2 * k * H.τ = 3 * H.V.card := by
  have blowup : ∀ t p, t = 2 ∨ t = 3 → 0 < p →
      ∃ H : HypergraphK (t * p), H.V.Nonempty ∧ H.IsRegular 3 ∧
        2 * (t * p) * H.τ = 3 * H.V.card := by
    intro t p ht hp
    refine ⟨blow t p, ⟨0, mem_range.2 (by omega)⟩, blow_regular t p ht, ?_⟩
    rw [blow_τ t p ht hp]
    change _ = 3 * (range (4 * p)).card
    rw [card_range]
    rcases ht with rfl | rfl <;> omega
  by_cases h2 : k % 2 = 0
  · obtain ⟨p, rfl⟩ : ∃ p, k = 2 * p := ⟨k / 2, by omega⟩
    exact blowup 2 p (Or.inl rfl) (by omega)
  by_cases h3 : k % 3 = 0
  · obtain ⟨p, rfl⟩ : ∃ p, k = 3 * p := ⟨k / 3, by omega⟩
    exact blowup 3 p (Or.inr rfl) (by omega)
  obtain ⟨H, hV, _, hr, _, hs⟩ := sharp_every_odd k (by omega) (Nat.odd_iff.2 (by omega))
  exact ⟨H, hV, hr, hs⟩

end HypergraphK
