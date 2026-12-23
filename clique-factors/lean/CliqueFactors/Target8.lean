import CliqueFactors.Target5
import Mathlib.Combinatorics.Hall.Basic

/-!
# Target 8: Theorem C, conditional on the `r = 3` theorem of Li and Zhang
-/

namespace CliqueFactors

open Finset
open scoped Classical

universe u

/-- The `r = 3` Bollobás–Komlós–Tuza degree-sequence theorem (Li–Zhang).  Used as a hypothesis,
never as an axiom: every graph on `3m` vertices with `d_i ≥ m + i` for `i < m` and
`d_{m+1} ≥ 2m` has a triangle factor. -/
def LiZhang_r3 : Prop :=
  ∀ (W : Type u) [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] (m : ℕ)
    (e : Fin (3 * m) ≃ W), (Monotone fun i => G.degree (e i)) → BKT G 3 m e → HasCliqueFactor G 3

variable {V : Type u} [Fintype V]

/-- extend an equitable colouring of `univ \ T` with classes of size 3 by an injective choice of a
class without neighbours for every vertex of the clique `T` -/
theorem extend_colouring (F : SimpleGraph V) (m : ℕ) (T : Finset V) (hT : T.card = m)
    (d : V → ℕ) (hd : Equit F (univ \ T) m 3 d) (f : T → ℕ) (hf : Function.Injective f)
    (hfm : ∀ t, f t < m) (hav : ∀ t : T, ∀ x ∈ univ \ T, F.Adj t.1 x → d x ≠ f t) :
    HasEquitable F m 4 := by
  obtain ⟨d1, d2, d3⟩ := hd
  set c : V → ℕ := fun v => if h : v ∈ T then f ⟨v, h⟩ else d v with hc
  have cT : ∀ v (h : v ∈ T), c v = f ⟨v, h⟩ := fun v h => dif_pos h
  have cW : ∀ v, v ∉ T → c v = d v := fun v h => dif_neg h
  have inW : ∀ v, v ∉ T → v ∈ univ \ T := fun v h => mem_sdiff.2 ⟨mem_univ _, h⟩
  have surj : ∀ i < m, ∃ t : T, f t = i := by
    have h1 : univ.image f = range m := by
      refine eq_of_subset_of_card_le (fun i hi => ?_) ?_
      · obtain ⟨t, _, rfl⟩ := mem_image.1 hi
        exact mem_range.2 (hfm t)
      · rw [card_image_of_injective _ hf, card_univ, Fintype.card_coe, card_range, hT]
    intro i hi
    have : i ∈ univ.image f := by rw [h1]; exact mem_range.2 hi
    obtain ⟨t, _, h⟩ := mem_image.1 this
    exact ⟨t, h⟩
  refine hasEquitable_of_equit (c := c) ⟨fun v _ => ?_, ?_, fun i hi => ?_⟩
  · by_cases h : v ∈ T
    · rw [cT v h]; exact hfm _
    · rw [cW v h]; exact d1 v (inW v h)
  · intro a _ b _ hab e
    by_cases ha : a ∈ T <;> by_cases hb : b ∈ T
    · rw [cT a ha, cT b hb] at e
      exact hab.ne (congrArg Subtype.val (hf e))
    · rw [cT a ha, cW b hb] at e
      exact hav ⟨a, ha⟩ b (inW b hb) hab e.symm
    · rw [cW a ha, cT b hb] at e
      exact hav ⟨b, hb⟩ a (inW a ha) hab.symm e
    · rw [cW a ha, cW b hb] at e
      exact d2 a (inW a ha) b (inW b hb) hab e
  · obtain ⟨t, ht⟩ := surj i hi
    have : cls univ c i = insert t.1 (cls (univ \ T) d i) := by
      ext v
      rw [mem_cls, mem_insert, mem_cls]
      constructor
      · rintro ⟨_, h⟩
        by_cases hv : v ∈ T
        · rw [cT v hv, ← ht] at h
          exact Or.inl (congrArg Subtype.val (hf h))
        · rw [cW v hv] at h
          exact Or.inr ⟨inW v hv, h⟩
      · rintro (rfl | ⟨hv, h⟩)
        · exact ⟨mem_univ _, by rw [cT _ t.2]; exact ht⟩
        · exact ⟨mem_univ _, by rw [cW _ (mem_sdiff.1 hv).2]; exact h⟩
    have hnot : t.1 ∉ cls (univ \ T) d i := fun h => (mem_sdiff.1 (mem_cls.1 h).1).2 t.2
    rw [this, card_insert_of_notMem hnot, d3 i hi]

/-- the induced `r = 3` instance: apply Li–Zhang to `G − T` -/
theorem colour_rest (hLZ : LiZhang_r3.{u}) (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (W : Finset V) (hW : W.card = 3 * m) (F : SimpleGraph V) (hF : F = Gᶜ)
    (hstar : Star F univ m) : ∃ d, Equit F W m 3 d := by
  set H : SimpleGraph W := G.comap Subtype.val with hH
  have hWc : Fintype.card W = 3 * m := by rw [Fintype.card_coe, hW]
  obtain ⟨H', hH'⟩ : ∃ H' : SimpleGraph W, H' = Hᶜ := ⟨_, rfl⟩
  have hadj : ∀ a b : W, H'.Adj a b ↔ F.Adj a.1 b.1 := fun a b => by
    rw [hH', hF, SimpleGraph.compl_adj, SimpleGraph.compl_adj, hH, SimpleGraph.comap_adj, Ne,
      Subtype.ext_iff]
  have degle : ∀ w : W, deg H' univ w ≤ deg F univ w.1 := fun w => by
    unfold deg
    refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    exact mem_filter.2 ⟨mem_univ _, (hadj w x).1 (mem_filter.1 hx).2⟩
  have count : ∀ t, (univ.filter fun w : W => t ≤ deg H' univ w).card
      ≤ (univ.filter fun v => t ≤ deg F univ v).card := fun t => by
    refine card_le_card_of_injOn Subtype.val (fun x hx => ?_) Subtype.val_injective.injOn
    exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hx).2.trans (degle x)⟩
  have hstar' : Star H' univ m :=
    ⟨fun i h1 h2 => (count _).trans_lt (hstar.1 i h1 h2), (count _).trans hstar.2⟩
  obtain ⟨e, he⟩ := exists_sorted (fun w => H.degree w) (3 * m) hWc
  have hfac := hLZ W H m e he ((bkt_iff_star H 3 m (by omega) e he).2 (hH' ▸ hstar'))
  obtain ⟨C, hC⟩ := (cliqueFactor_iff_equitable H 3 m (by omega) hWc).1 hfac
  obtain ⟨C', hC'⟩ : ∃ C' : W → Fin m, (∀ a b, H'.Adj a b → C' a ≠ C' b) ∧
      ∀ i, (univ.filter fun w => C' w = i).card = 3 :=
    ⟨C, fun a b h => C.valid (hH' ▸ h), hC⟩
  set d : V → ℕ := fun v => if h : v ∈ W then (C' ⟨v, h⟩).val else 0 with hd
  have dW : ∀ v (h : v ∈ W), d v = (C' ⟨v, h⟩).val := fun v h => dif_pos h
  refine ⟨d, fun v hv => ?_, fun a ha b hb hab e => ?_, fun i hi => ?_⟩
  · rw [dW v hv]; exact (C' _).isLt
  · rw [dW a ha, dW b hb] at e
    exact hC'.1 _ _ ((hadj ⟨a, ha⟩ ⟨b, hb⟩).2 hab) (Fin.val_injective e)
  · have : cls W d i = (univ.filter fun w : W => C' w = ⟨i, hi⟩).map (Function.Embedding.subtype _) := by
      ext v
      rw [mem_cls, mem_map]
      constructor
      · rintro ⟨hv, h⟩
        rw [dW v hv] at h
        exact ⟨⟨v, hv⟩, mem_filter.2 ⟨mem_univ _, Fin.ext h⟩, rfl⟩
      · rintro ⟨w, hw, rfl⟩
        refine ⟨w.2, ?_⟩
        show d w.1 = i
        rw [dW _ w.2]
        exact congrArg Fin.val (mem_filter.1 hw).2
    rw [this, card_map]
    exact hC'.2 _

/-- **Target 8**, complement form -/
theorem theorem_C_complement (hLZ : LiZhang_r3.{u}) (G : SimpleGraph V) [DecidableRel G.Adj]
    (m : ℕ) (hn : Fintype.card V = 4 * m) (hstar : Star Gᶜ univ m) (T : Finset V)
    (hT : T.card = m) (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) : HasEquitable Gᶜ m 4 := by
  obtain ⟨F, hF⟩ : ∃ F : SimpleGraph V, F = Gᶜ := ⟨_, rfl⟩
  rw [← hF] at hstar ⊢
  set W := univ \ T with hWd
  have hW : W.card = 3 * m := by
    rw [hWd, card_sdiff_of_subset (subset_univ _), card_univ, hn, hT]; omega
  have inW : ∀ v, v ∈ W ↔ v ∉ T := fun v => by rw [hWd, mem_sdiff]; simp
  have clique : ∀ a ∈ T, ∀ b ∈ T, a ≠ b → F.Adj a b := fun a ha b hb h =>
    by
    rw [hF]; exact (SimpleGraph.compl_adj G a b).2 ⟨h, hind a ha b hb⟩
  -- degree in `F` of a vertex of `T`
  have degT : ∀ t ∈ T, deg F univ t = (m - 1) + deg F W t := by
    intro t ht
    have h1 : univ.filter (F.Adj t) = T.erase t ∪ W.filter (F.Adj t) := by
      ext v
      rw [mem_filter, mem_union, mem_erase, mem_filter, inW]
      constructor
      · rintro ⟨_, h⟩
        by_cases hv : v ∈ T
        · exact Or.inl ⟨h.ne', hv⟩
        · exact Or.inr ⟨hv, h⟩
      · rintro (⟨h, hv⟩ | ⟨_, h⟩)
        · exact ⟨mem_univ _, clique t ht v hv h.symm⟩
        · exact ⟨mem_univ _, h⟩
    have h2 : Disjoint (T.erase t) (W.filter (F.Adj t)) :=
      disjoint_left.2 fun v hv h => (inW v).1 (mem_filter.1 h).1 (mem_of_mem_erase hv)
    unfold deg
    rw [h1, card_union_of_disjoint h2, card_erase_of_mem ht, hT]
  -- at most `m − k` vertices of `T` have `k ≥ 2` neighbours outside `T`
  have count : ∀ k, 2 ≤ k → k ≤ m → (T.filter fun t => k ≤ deg F W t).card + k ≤ m := by
    intro k hk hkm
    have h1 : (T.filter fun t => k ≤ deg F W t)
        ⊆ univ.filter fun v => 2 * m - (m + 1 - k) ≤ deg F univ v := by
      intro t ht
      obtain ⟨htT, h⟩ := mem_filter.1 ht
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [degT t htT]; omega
    have h2 := hstar.1 (m + 1 - k) (by omega) (by omega)
    have := card_le_card h1
    omega
  have large : ∀ t ∈ T, ∀ k, k ≤ deg F W t → 2 ≤ k → k ≤ m := by
    intro t ht k hk h2
    by_contra h
    have h1 : t ∈ univ.filter fun v => 2 * m - 1 ≤ deg F univ v := by
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [degT t ht]; omega
    have := card_pos.2 ⟨t, h1⟩
    have hm : 1 < m := by
      by_contra hm
      have hm0 : 0 < m := by
        rcases Nat.eq_zero_or_pos m with h0 | h0
        · rw [h0, card_eq_zero] at hT
          rw [hT] at ht
          exact absurd ht (notMem_empty _)
        · exact h0
      have m1 : m = 1 := by omega
      -- two vertices of degree at least 1 = m
      obtain ⟨x, hx⟩ : (W.filter (F.Adj t)).Nonempty := card_pos.1 (by unfold deg at hk; omega)
      obtain ⟨hxW, hx⟩ := mem_filter.1 hx
      have big : ({t, x} : Finset V) ⊆ univ.filter fun v => m ≤ deg F univ v := by
        intro v hv
        refine mem_filter.2 ⟨mem_univ _, ?_⟩
        rw [m1]
        refine card_pos.2 ?_
        rcases mem_insert.1 hv with rfl | hv
        · exact ⟨x, mem_filter.2 ⟨mem_univ _, hx⟩⟩
        · rw [mem_singleton.1 hv]; exact ⟨t, mem_filter.2 ⟨mem_univ _, hx.symm⟩⟩
      have := (card_le_card big).trans hstar.2
      rw [card_pair hx.ne] at this
      omega
    have := hstar.1 1 le_rfl hm
    omega
  -- the classes available to a vertex of `T`
  have avail : ∀ d : V → ℕ, (∀ v ∈ W, d v < m) → ∀ t,
      m - deg F W t ≤ (range m \ (W.filter (F.Adj t)).image d).card := by
    intro d _ t
    have h1 := le_card_sdiff ((W.filter (F.Adj t)).image d) (range m)
    have h2 : ((W.filter (F.Adj t)).image d).card ≤ deg F W t := by
      unfold deg; exact card_image_le
    rw [card_range] at h1
    omega
  -- Hall's theorem, then `extend_colouring`
  have finish : ∀ d : V → ℕ, Equit F W m 3 d →
      (∀ s : Finset T, s.card
        ≤ (s.biUnion fun t => range m \ (W.filter (F.Adj t.1)).image d).card) →
      HasEquitable F m 4 := by
    intro d hd hall
    obtain ⟨f, hf, hfm⟩ := (all_card_le_biUnion_card_iff_exists_injective _).1 hall
    refine extend_colouring F m T hT d hd f hf
      (fun t => mem_range.1 (mem_sdiff.1 (hfm t)).1) fun t x hx hadj e => ?_
    exact (mem_sdiff.1 (hfm t)).2 (mem_image.2 ⟨x, mem_filter.2 ⟨hx, hadj⟩, e⟩)
  have sub : ∀ (s : Finset T) (k : ℕ), (∀ t ∈ s, k ≤ deg F W t.1) →
      s.card ≤ (T.filter fun t => k ≤ deg F W t).card := by
    intro s k h
    refine card_le_card_of_injOn Subtype.val (fun t ht => ?_) Subtype.val_injective.injOn
    exact mem_filter.2 ⟨t.2, h t ht⟩
  have le_T : ∀ s : Finset T, s.card ≤ m := fun s => by
    have := card_le_univ s
    rwa [Fintype.card_coe, hT] at this
  by_cases hlow : ∃ t ∈ T, deg F univ t < m
  · -- case 1
    obtain ⟨t1, ht1, hl⟩ := hlow
    obtain ⟨d, hd⟩ := colour_rest hLZ G m W hW F hF hstar
    refine finish d hd fun s => ?_
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    obtain ⟨t, ht, hmin⟩ := exists_min_image s (fun t => deg F W t.1) h
    refine le_trans ?_ (card_le_card (subset_biUnion_of_mem _ ht))
    refine le_trans ?_ (avail d hd.1 t.1)
    have h1 := sub s _ hmin
    have hs := le_T s
    rcases Nat.lt_or_ge (deg F W t.1) 2 with hk | hk
    · rcases Nat.eq_zero_or_pos (deg F W t.1) with h0 | h0
      · omega
      have k1 : deg F W t.1 = 1 := by omega
      have : (T.filter fun t' => deg F W t.1 ≤ deg F W t') ⊆ T.erase t1 := by
        intro x hx
        obtain ⟨hxT, hx⟩ := mem_filter.1 hx
        refine mem_erase.2 ⟨fun e => ?_, hxT⟩
        rw [e] at hx
        have := degT t1 ht1
        omega
      have := card_le_card this
      rw [card_erase_of_mem ht1, hT] at this
      omega
    · have := count _ hk (large t.1 t.2 _ le_rfl hk)
      omega
  · -- case 2: all vertices of `T` have degree at least `m`
    push Not at hlow
    have bigT : T = univ.filter fun v => m ≤ deg F univ v :=
      eq_of_subset_of_card_le (fun t ht => mem_filter.2 ⟨mem_univ _, hlow t ht⟩)
        (hstar.2.trans hT.ge)
    have lowW : ∀ x ∈ W, deg F univ x + 1 ≤ m := by
      intro x hx
      by_contra h
      apply (inW x).1 hx
      rw [bigT]
      exact mem_filter.2 ⟨mem_univ _, by omega⟩
    have degW : ∀ x, deg F W x ≤ deg F univ x := fun x =>
      card_le_card (filter_subset_filter _ (subset_univ _))
    rcases Nat.eq_zero_or_pos m with hm0 | hm0
    · exact finish (fun _ => 0)
        ⟨fun x hx => by rw [card_eq_zero.1 (by omega : W.card = 0)] at hx
                        exact absurd hx (notMem_empty _),
         fun x hx => by rw [card_eq_zero.1 (by omega : W.card = 0)] at hx
                        exact absurd hx (notMem_empty _),
         fun i hi => by omega⟩
        fun s => (le_T s).trans (by omega)
    have out1 : ∀ t ∈ T, 1 ≤ deg F W t := fun t ht => by
      have := degT t ht; have := hlow t ht; omega
    -- a vertex of `T` with exactly one neighbour outside `T`
    obtain ⟨v, hv, hv1⟩ : ∃ v ∈ T, deg F W v = 1 := by
      by_contra h
      push Not at h
      have all2 : ∀ t ∈ T, 2 ≤ deg F W t := fun t ht => by
        have := out1 t ht; have := h t ht; omega
      obtain ⟨t, ht⟩ : T.Nonempty := card_pos.1 (by omega)
      have hm2 := large t ht 2 (all2 t ht) le_rfl
      have := count 2 le_rfl hm2
      rw [filter_true_of_mem all2, hT] at this
      omega
    obtain ⟨b, hb⟩ := card_eq_one.1 (show (W.filter (F.Adj v)).card = 1 by unfold deg at hv1; exact hv1)
    have hbm : b ∈ W.filter (F.Adj v) := by rw [hb]; exact mem_singleton_self _
    obtain ⟨hbW, hvb⟩ := mem_filter.1 hbm
    -- `b` is not adjacent to all of `T`
    set S := T.filter fun t => F.Adj t b with hS
    have hbS : deg F W b + S.card ≤ m - 1 := by
      have h1 : W.filter (F.Adj b) ∪ S ⊆ univ.filter (F.Adj b) := by
        intro x hx
        rcases mem_union.1 hx with h | h
        · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2⟩
        · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 h).2.symm⟩
      have h2 : Disjoint (W.filter (F.Adj b)) S :=
        disjoint_left.2 fun x hx h => (inW x).1 (mem_filter.1 hx).1 (mem_filter.1 h).1
      have h3 := card_le_card h1
      rw [card_union_of_disjoint h2] at h3
      have := lowW b hbW
      unfold deg at this ⊢
      omega
    have nonadj : (T.filter fun t => ¬ F.Adj t b).Nonempty := by
      rw [← card_pos]
      have := card_filter_add_card_filter_not (s := T) (fun t => F.Adj t b)
      rw [← hS, hT] at this
      omega
    obtain ⟨t0, ht0, hmin0⟩ := exists_min_image _ (fun t => deg F W t) nonadj
    obtain ⟨ht0T, ht0b⟩ := mem_filter.1 ht0
    set k := deg F W t0 with hk
    set N := W.filter (F.Adj t0) with hN
    have hkS : k ≤ S.card := by
      rcases Nat.lt_or_ge k 2 with h | h
      · have : 0 < S.card := card_pos.2 ⟨v, mem_filter.2 ⟨hv, hvb⟩⟩
        omega
      · have h1 : (T.filter fun t => ¬ F.Adj t b) ⊆ T.filter fun t => k ≤ deg F W t := by
          intro t ht
          exact mem_filter.2 ⟨(mem_filter.1 ht).1, hmin0 t ht⟩
        have h2 := count k h (large t0 ht0T k le_rfl h)
        have h3 := card_filter_add_card_filter_not (s := T) (fun t => F.Adj t b)
        rw [← hS, hT] at h3
        have := card_le_card h1
        omega
    have bN : b ∉ N := fun h => ht0b (mem_filter.1 h).2
    -- add the edges from `b` to the neighbours of `t0`
    obtain ⟨H, Hadj⟩ : ∃ H : SimpleGraph V, ∀ x y,
        H.Adj x y ↔ F.Adj x y ∨ (x = b ∧ y ∈ N) ∨ (y = b ∧ x ∈ N) :=
      ⟨{ Adj := fun x y => F.Adj x y ∨ (x = b ∧ y ∈ N) ∨ (y = b ∧ x ∈ N)
         symm := ⟨fun x y h => by
          rcases h with h | h | h
          exacts [Or.inl h.symm, Or.inr (Or.inr h), Or.inr (Or.inl h)]⟩
         loopless := ⟨fun x h => by
          rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
          exacts [h.ne rfl, bN (h1 ▸ h2), bN (h1 ▸ h2)]⟩ }, fun _ _ => Iff.rfl⟩
    have degH : ∀ x ∈ W, deg H W x + 1 ≤ m := by
      intro x hx
      by_cases hxb : x = b
      · have : W.filter (H.Adj x) ⊆ W.filter (F.Adj b) ∪ N := by
          intro y hy
          obtain ⟨hyW, h⟩ := mem_filter.1 hy
          rw [mem_union, mem_filter]
          rcases (Hadj _ _).1 h with h | ⟨_, h⟩ | ⟨_, h⟩
          · exact Or.inl ⟨hyW, hxb ▸ h⟩
          · exact Or.inr h
          · exact absurd (hxb ▸ h) bN
        have h1 := (card_le_card this).trans (card_union_le _ _)
        have hNc : N.card = k := rfl
        unfold deg at hbS ⊢
        omega
      by_cases hxN : x ∈ N
      · have : W.filter (H.Adj x) ⊆ insert b (W.filter (F.Adj x)) := by
          intro y hy
          obtain ⟨hyW, h⟩ := mem_filter.1 hy
          rw [mem_insert, mem_filter]
          rcases (Hadj _ _).1 h with h | ⟨h, _⟩ | ⟨h, _⟩
          · exact Or.inr ⟨hyW, h⟩
          · exact absurd h hxb
          · exact Or.inl h
        have h1 := (card_le_card this).trans (card_insert_le _ _)
        have h2 : (insert t0 (W.filter (F.Adj x))) ⊆ univ.filter (F.Adj x) := by
          intro y hy
          rcases mem_insert.1 hy with rfl | hy
          · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hxN).2.symm⟩
          · exact mem_filter.2 ⟨mem_univ _, (mem_filter.1 hy).2⟩
        have h3 := card_le_card h2
        rw [card_insert_of_notMem fun h => (inW t0).1 (mem_filter.1 h).1 ht0T] at h3
        have := lowW x hx
        unfold deg at this ⊢
        omega
      · have : W.filter (H.Adj x) ⊆ W.filter (F.Adj x) := by
          intro y hy
          obtain ⟨hyW, h⟩ := mem_filter.1 hy
          rcases (Hadj _ _).1 h with h | ⟨h, _⟩ | ⟨_, h⟩
          · exact mem_filter.2 ⟨hyW, h⟩
          · exact absurd h hxb
          · exact absurd h hxN
        have h1 := card_le_card this
        have := lowW x hx
        have := degW x
        unfold deg at *
        omega
    -- Corrádi–Hajnal
    obtain ⟨d, d1, d2, d3⟩ := hs_all V m H W 3 hW degH
    have hd : Equit F W m 3 d :=
      ⟨d1, fun x hx y hy h => d2 x hx y hy ((Hadj _ _).2 (Or.inl h)), d3⟩
    have db : d b < m := d1 b hbW
    have t0b : d b ∈ range m \ (W.filter (F.Adj t0)).image d := by
      refine mem_sdiff.2 ⟨mem_range.2 db, fun h => ?_⟩
      obtain ⟨x, hx, e⟩ := mem_image.1 h
      exact d2 b hbW x (mem_filter.1 hx).1 ((Hadj _ _).2 (Or.inr (Or.inl ⟨rfl, hx⟩))) e.symm
    have vav : range m \ {d b} = range m \ (W.filter (F.Adj v)).image d := by
      rw [hb, image_singleton]
    refine finish d hd fun s => ?_
    rcases s.eq_empty_or_nonempty with h | h
    · simp [h]
    by_cases hvs : (⟨v, hv⟩ : T) ∈ s
    · by_cases hsT : s.card < m
      · refine le_trans ?_ (card_le_card (subset_biUnion_of_mem _ hvs))
        show s.card ≤ (range m \ (W.filter (F.Adj v)).image d).card
        rw [← vav, card_sdiff_of_subset (by simpa using db), card_range, card_singleton]
        omega
      · have hsu : s = univ := eq_of_subset_of_card_le (subset_univ _)
          (by rw [card_univ, Fintype.card_coe, hT]; omega)
        have : range m ⊆ s.biUnion fun t => range m \ (W.filter (F.Adj t.1)).image d := by
          intro i hi
          rw [mem_biUnion]
          by_cases hib : i = d b
          · exact ⟨⟨t0, ht0T⟩, hsu ▸ mem_univ _, hib ▸ t0b⟩
          · refine ⟨⟨v, hv⟩, hvs, ?_⟩
            show i ∈ range m \ (W.filter (F.Adj v)).image d
            rw [← vav]
            exact mem_sdiff.2 ⟨hi, by rwa [mem_singleton]⟩
        have h1 := card_le_card this
        rw [card_range] at h1
        exact (le_T s).trans h1
    obtain ⟨t, ht, hmin⟩ := exists_min_image s (fun t => deg F W t.1) h
    refine le_trans ?_ (card_le_card (subset_biUnion_of_mem _ ht))
    refine le_trans ?_ (avail d d1 t.1)
    have h1 := sub s _ hmin
    have o1 := out1 t.1 t.2
    rcases Nat.lt_or_ge (deg F W t.1) 2 with hk2 | hk2
    · have : s ⊆ univ.erase ⟨v, hv⟩ := fun x hx =>
        mem_erase.2 ⟨fun e => hvs (e ▸ hx), mem_univ _⟩
      have := card_le_card this
      rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_coe, hT] at this
      omega
    · have := count _ hk2 (large t.1 t.2 _ le_rfl hk2)
      omega

/-- **Target 8** (Theorem C).  Assuming the `r = 3` theorem, a graph on `4m` vertices satisfying
the `r = 4` hypothesis and having an independent set of size `m` has a `K₄`-factor. -/
theorem theorem_C (hLZ : LiZhang_r3.{u}) (G : SimpleGraph V) [DecidableRel G.Adj] (m : ℕ)
    (e : Fin (4 * m) ≃ V) (he : Monotone fun i => G.degree (e i)) (h : BKT G 4 m e)
    (T : Finset V) (hT : T.card = m) (hind : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) :
    HasCliqueFactor G 4 :=
  factor_of_hasEquitable (theorem_C_complement hLZ G m
    (by rw [← Fintype.card_congr e, Fintype.card_fin])
    ((bkt_iff_star G 4 m (by omega) e he).1 h) T hT hind)

end CliqueFactors
