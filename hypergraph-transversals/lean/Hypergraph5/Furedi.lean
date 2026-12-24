import Hypergraph5.Target21
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Füredi's theorem for 3-uniform multi-hypergraphs

Every fractional matching `w` of a finite 3-uniform multi-hypergraph is matched by an integral
matching `M` with `3 · Σ w ≤ 7 · |M|`.  The proof follows the iterative-rounding argument of
Chan and Lau: move to a fractional matching whose support is no larger than its set of tight
vertices, pick a tight vertex of degree at most 3 and a heavy edge there, and recurse.
-/

namespace FurediProof

open Finset

variable {ι : Type} [DecidableEq ι] (t : ι → Finset (Finset ℕ))

/-- total weight at the vertex `v` of the edges in `S` -/
def load (S : Finset ι) (w : ι → ℚ) (v : Finset ℕ) : ℚ := ∑ i ∈ S.filter (fun i => v ∈ t i), w i

structure Feas (S : Finset ι) (w : ι → ℚ) : Prop where
  nn : ∀ i ∈ S, 0 ≤ w i
  le : ∀ v, load t S w v ≤ 1

def supp (S : Finset ι) (w : ι → ℚ) : Finset ι := S.filter fun i => w i ≠ 0
def tight (S : Finset ι) (w : ι → ℚ) : Finset (Finset ℕ) :=
  (S.biUnion t).filter fun v => load t S w v = 1
def zeros (S : Finset ι) (w : ι → ℚ) : Finset ι := S.filter fun i => w i = 0

/-- If the support is larger than the set of tight vertices, there is a direction in which to
move that keeps tight vertices tight, zeros zero, and does not lose weight. -/
theorem direction (S : Finset ι) (w : ι → ℚ) (h : (tight t S w).card < (supp S w).card) :
    ∃ d : ι → ℚ, (∀ i, i ∉ supp S w → d i = 0) ∧ (∃ i ∈ supp S w, d i ≠ 0) ∧
      (∀ v ∈ tight t S w, load t S d v = 0) ∧ 0 ≤ ∑ i ∈ S, d i := by
  classical
  set A := supp S w with hA
  set T := tight t S w with hT
  let L : (A → ℚ) →ₗ[ℚ] (T → ℚ) :=
    { toFun := fun x v => ∑ i : A, if (v : Finset ℕ) ∈ t i then x i else 0
      map_add' := fun x y => by
        funext v
        simp only [Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun i _ => by split <;> simp
      map_smul' := fun c x => by
        funext v
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
        exact sum_congr rfl fun i _ => by split <;> simp }
  have hker : LinearMap.ker L ≠ ⊥ := by
    refine LinearMap.ker_ne_bot_of_finrank_lt ?_
    simpa [Module.finrank_fintype_fun_eq_card] using h
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).1 hker
  let d : ι → ℚ := fun i => if hi : i ∈ A then x ⟨i, hi⟩ else 0
  have dout : ∀ i, i ∉ A → d i = 0 := fun i hi => dif_neg hi
  have dne : ∃ i ∈ A, d i ≠ 0 := by
    by_contra hc
    push Not at hc
    refine hx0 (funext fun i => ?_)
    have := hc i i.2
    simpa [d, i.2] using this
  have dload : ∀ v ∈ T, load t S d v = 0 := by
    intro v hv
    have k := congrFun (LinearMap.mem_ker.1 hx) ⟨v, hv⟩
    have e : ∑ i : A, (if v ∈ t i then x i else 0) = ∑ i ∈ A, if v ∈ t i then d i else 0 := by
      rw [← sum_coe_sort A]
      exact sum_congr rfl fun i _ => by simp [d, i.2]
    change ∑ i : A, (if v ∈ t i then x i else 0) = 0 at k
    rw [e, ← sum_filter] at k
    unfold load
    rw [← k]
    symm
    refine sum_subset (filter_subset_filter _ (filter_subset _ _)) fun i hi hni => ?_
    refine dout i fun hiA => hni (mem_filter.2 ⟨hiA, (mem_filter.1 hi).2⟩)
  by_cases hs : 0 ≤ ∑ i ∈ S, d i
  · exact ⟨d, dout, dne, dload, hs⟩
  · refine ⟨fun i => -d i, fun i hi => by simp [dout i hi], ?_, fun v hv => ?_, ?_⟩
    · obtain ⟨i, hi, k⟩ := dne
      exact ⟨i, hi, neg_ne_zero.2 k⟩
    · have := dload v hv
      unfold load at this ⊢
      rw [sum_neg_distrib, this, neg_zero]
    · rw [sum_neg_distrib]; linarith [not_le.1 hs]

/-- One step: a feasible point with at least the same weight and strictly more zeros plus tight
vertices. -/
theorem step (ht : ∀ i, (t i).Nonempty) (S : Finset ι) (w : ι → ℚ) (hw : Feas t S w)
    (h : (tight t S w).card < (supp S w).card) :
    ∃ w', Feas t S w' ∧ ∑ i ∈ S, w i ≤ ∑ i ∈ S, w' i ∧
      (zeros S w).card + (tight t S w).card < (zeros S w').card + (tight t S w').card := by
  classical
  obtain ⟨d, dout, ⟨i0, hi0, di0⟩, dload, dsum⟩ := direction t S w h
  -- the constraints that bound the step length
  let B1 := (supp S w).filter fun i => d i < 0
  let B2 := (S.biUnion t).filter fun v => 0 < load t S d v
  let R : Finset ℚ := B1.image (fun i => w i / (-d i))
    ∪ B2.image (fun v => (1 - load t S w v) / load t S d v)
  have hR : R.Nonempty := by
    by_cases k : ∃ i ∈ supp S w, d i < 0
    · obtain ⟨i, hi, hd⟩ := k
      exact ⟨_, mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hi, hd⟩))⟩
    · push Not at k
      have dnn : ∀ i, 0 ≤ d i := fun i => by
        by_cases hi : i ∈ supp S w
        · exact k i hi
        · rw [dout i hi]
      have dpos : 0 < d i0 := lt_of_le_of_ne (dnn i0) (Ne.symm di0)
      have i0S : i0 ∈ S := (mem_filter.1 hi0).1
      obtain ⟨v, hv⟩ := ht i0
      have pos : 0 < load t S d v :=
        lt_of_lt_of_le dpos (single_le_sum (fun i _ => dnn i) (mem_filter.2 ⟨i0S, hv⟩))
      exact ⟨_, mem_union_right _ (mem_image_of_mem _
        (mem_filter.2 ⟨mem_biUnion.2 ⟨i0, i0S, hv⟩, pos⟩))⟩
  set l := R.min' hR with hl
  have l_le : ∀ r ∈ R, l ≤ r := fun r hr => R.min'_le r hr
  have B1mem : ∀ i ∈ supp S w, d i < 0 → l * (-d i) ≤ w i := fun i hi hd => by
    have := l_le _ (mem_union_left _ (mem_image_of_mem _ (mem_filter.2 ⟨hi, hd⟩ : i ∈ B1)))
    rwa [le_div_iff₀ (neg_pos.2 hd)] at this
  have B2mem : ∀ v ∈ S.biUnion t, 0 < load t S d v → l * load t S d v ≤ 1 - load t S w v := by
    intro v hv hd
    have := l_le _ (mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨hv, hd⟩ : v ∈ B2)))
    rwa [le_div_iff₀ hd] at this
  have l0 : 0 ≤ l := by
    refine le_min' _ _ _ fun r hr => ?_
    rcases mem_union.1 hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 hr
      obtain ⟨hi, hd⟩ := mem_filter.1 hi
      exact div_nonneg (hw.nn i (mem_filter.1 hi).1) (neg_nonneg.2 hd.le)
    · obtain ⟨v, hv, rfl⟩ := mem_image.1 hr
      exact div_nonneg (by linarith [hw.le v]) (mem_filter.1 hv).2.le
  set w' : ι → ℚ := fun i => w i + l * d i with hw'
  have load' : ∀ v, load t S w' v = load t S w v + l * load t S d v := fun v => by
    unfold load
    rw [mul_sum, ← sum_add_distrib]
  have feas : Feas t S w' := by
    refine ⟨fun i hi => ?_, fun v => ?_⟩
    · by_cases hs : i ∈ supp S w
      · rcases lt_or_ge (d i) 0 with hd | hd
        · have := B1mem i hs hd
          simp only [hw']; linarith
        · exact add_nonneg (hw.nn i hi) (mul_nonneg l0 hd)
      · simp only [hw', dout i hs, mul_zero, add_zero]; exact hw.nn i hi
    · rw [load']
      rcases le_or_gt (load t S d v) 0 with hd | hd
      · have := mul_nonpos_of_nonneg_of_nonpos l0 hd
        linarith [hw.le v]
      · by_cases hv : v ∈ S.biUnion t
        · linarith [B2mem v hv hd]
        · have : load t S d v = 0 := sum_eq_zero fun i hi => by
            obtain ⟨hiS, hvi⟩ := mem_filter.1 hi
            exact absurd (mem_biUnion.2 ⟨i, hiS, hvi⟩) hv
          linarith
  have zsub : zeros S w ⊆ zeros S w' := by
    intro i hi
    obtain ⟨hiS, h0⟩ := mem_filter.1 hi
    have : i ∉ supp S w := fun k => (mem_filter.1 k).2 h0
    exact mem_filter.2 ⟨hiS, by simp [hw', h0, dout i this]⟩
  have tsub : tight t S w ⊆ tight t S w' := by
    intro v hv
    refine mem_filter.2 ⟨(mem_filter.1 hv).1, ?_⟩
    rw [load', dload v hv, mul_zero, add_zero]
    exact (mem_filter.1 hv).2
  refine ⟨w', feas, ?_, ?_⟩
  · simp only [hw']
    rw [sum_add_distrib, ← mul_sum]
    have := mul_nonneg l0 dsum
    linarith
  · have hmem := R.min'_mem hR
    rw [← hl] at hmem
    rcases mem_union.1 hmem with hr | hr
    · obtain ⟨i, hi, e⟩ := mem_image.1 hr
      obtain ⟨hi, hd⟩ := mem_filter.1 hi
      have new : i ∈ zeros S w' := by
        refine mem_filter.2 ⟨(mem_filter.1 hi).1, ?_⟩
        simp only [hw', ← e]
        have := hd.ne
        field_simp
        ring
      have old : i ∉ zeros S w := fun k => (mem_filter.1 hi).2 (mem_filter.1 k).2
      exact add_lt_add_of_lt_of_le (card_lt_card ⟨zsub, fun k => old (k new)⟩) (card_le_card tsub)
    · obtain ⟨v, hv, e⟩ := mem_image.1 hr
      obtain ⟨hv, hd⟩ := mem_filter.1 hv
      have new : v ∈ tight t S w' := by
        refine mem_filter.2 ⟨hv, ?_⟩
        rw [load', ← e, div_mul_cancel₀ _ hd.ne']
        ring
      have old : v ∉ tight t S w := fun k => by
        rw [dload v k] at hd
        exact lt_irrefl _ hd
      exact add_lt_add_of_le_of_lt (card_le_card zsub) (card_lt_card ⟨tsub, fun k => old (k new)⟩)

theorem basic (ht : ∀ i, (t i).Nonempty) (S : Finset ι) (w : ι → ℚ) (hw : Feas t S w) :
    ∃ w', Feas t S w' ∧ ∑ i ∈ S, w i ≤ ∑ i ∈ S, w' i ∧ (supp S w').card ≤ (tight t S w').card := by
  classical
  induction hn : S.card + (S.biUnion t).card - ((zeros S w).card + (tight t S w).card)
    using Nat.strong_induction_on generalizing w with
  | _ n ih =>
    by_cases h : (supp S w).card ≤ (tight t S w).card
    · exact ⟨w, hw, le_rfl, h⟩
    obtain ⟨w', f, le, gt⟩ := step t ht S w hw (not_le.1 h)
    have bz : (zeros S w').card ≤ S.card := card_filter_le _ _
    have bt : (tight t S w').card ≤ (S.biUnion t).card := card_filter_le _ _
    obtain ⟨w'', f', le', s⟩ := ih _ (by omega) w' f rfl
    exact ⟨w'', f', le.trans le', s⟩

theorem round (ht : ∀ i, (t i).card = 3) (S : Finset ι) (w : ι → ℚ) (hw : Feas t S w) :
    ∃ M ⊆ S, (M : Set ι).PairwiseDisjoint t ∧ 3 * ∑ i ∈ S, w i ≤ 7 * (M.card : ℚ) := by
  classical
  have ne : ∀ i, (t i).Nonempty := fun i => card_pos.1 (by rw [ht i]; norm_num)
  induction hn : S.card using Nat.strong_induction_on generalizing S w with
  | _ n ih =>
    obtain ⟨x, fx, le, sm⟩ := basic t ne S w hw
    set A := supp S x with hA
    set T := tight t S x with hT
    have eS : ∑ i ∈ S, x i = ∑ i ∈ A, x i := by
      symm
      exact sum_filter_ne_zero S
    by_cases hA0 : A = ∅
    · refine ⟨∅, empty_subset _, by simp, ?_⟩
      rw [eS, hA0, sum_empty] at le
      simp only [card_empty, Nat.cast_zero, mul_zero]
      linarith
    have loadA : ∀ v, load t S x v = load t A x v := fun v => by
      unfold load
      symm
      refine sum_subset (filter_subset_filter _ (filter_subset _ _)) fun i hi hni => ?_
      by_contra k
      obtain ⟨hiS, hv⟩ := mem_filter.1 hi
      exact hni (mem_filter.2 ⟨mem_filter.2 ⟨hiS, k⟩, hv⟩)
    have Tne : T.Nonempty := card_pos.1 ((card_pos.2 (nonempty_iff_ne_empty.2 hA0)).trans_le sm)
    have deg : ∃ v ∈ T, (A.filter fun i => v ∈ t i).card ≤ 3 := by
      by_contra hc
      push Not at hc
      have h1 : ∑ v ∈ T, (A.filter fun i => v ∈ t i).card ≤ ∑ i ∈ A, (t i).card := by
        have e : ∑ v ∈ T, (A.filter fun i => v ∈ t i).card
            = ∑ i ∈ A, (T.filter fun v => v ∈ t i).card :=
          sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := T) (t := A)
            (fun v i => v ∈ t i)
        rw [e]
        exact sum_le_sum fun i _ => card_le_card fun v hv => (mem_filter.1 hv).2
      have h2 : T.card * 4 ≤ ∑ v ∈ T, (A.filter fun i => v ∈ t i).card := by
        rw [← smul_eq_mul]
        exact card_nsmul_le_sum T _ 4 fun v hv => hc v hv
      rw [sum_congr rfl fun i _ => ht i, sum_const, smul_eq_mul] at h1
      have := Tne.card_pos
      omega
    obtain ⟨v, hv, hdeg⟩ := deg
    have v1 : load t A x v = 1 := by rw [← loadA]; exact (mem_filter.1 hv).2
    have heavy : ∃ e ∈ A.filter (fun i => v ∈ t i), (1:ℚ)/3 ≤ x e := by
      by_contra hc
      push Not at hc
      have hne : (A.filter fun i => v ∈ t i).Nonempty := by
        by_contra k
        rw [not_nonempty_iff_eq_empty] at k
        unfold load at v1
        rw [k, sum_empty] at v1
        exact zero_ne_one v1
      have h1 : load t A x v < ∑ _i ∈ A.filter (fun i => v ∈ t i), (1:ℚ)/3 :=
        sum_lt_sum_of_nonempty hne hc
      rw [v1, sum_const, nsmul_eq_mul] at h1
      have : ((A.filter fun i => v ∈ t i).card : ℚ) ≤ 3 := by exact_mod_cast hdeg
      linarith
    obtain ⟨e, he, xe⟩ := heavy
    obtain ⟨heA, hve⟩ := mem_filter.1 he
    have heS : e ∈ S := (mem_filter.1 heA).1
    set N := A.filter fun i => ¬ Disjoint (t i) (t e) with hN
    set S' := S.filter fun i => Disjoint (t i) (t e) with hS'
    have xnn : ∀ i ∈ A, 0 ≤ x i := fun i hi => fx.nn i (mem_filter.1 hi).1
    have nb : ∑ i ∈ N, x i ≤ 7/3 := by
      have split : ∑ i ∈ N, x i
          ≤ load t A x v + ∑ u ∈ (t e).erase v, (load t A x u - x e) := by
        have pt : ∀ i ∈ N, x i ≤ (if v ∈ t i then x i else 0)
            + ∑ u ∈ (t e).erase v, (if u ∈ t i ∧ i ≠ e then x i else 0) := by
          intro i hi
          obtain ⟨hiA, hd⟩ := mem_filter.1 hi
          have nn : ∀ u ∈ (t e).erase v, 0 ≤ (if u ∈ t i ∧ i ≠ e then x i else 0) :=
            fun u _ => by split <;> [exact xnn i hiA; exact le_rfl]
          by_cases k : v ∈ t i
          · rw [if_pos k]
            exact le_add_of_nonneg_right (sum_nonneg nn)
          · obtain ⟨u, hui, hue⟩ := not_disjoint_iff.1 hd
            have uv : u ≠ v := fun h => k (h ▸ hui)
            have ie : i ≠ e := fun h => k (h ▸ hve)
            rw [if_neg k, zero_add]
            refine le_trans ?_ (single_le_sum nn (mem_erase.2 ⟨uv, hue⟩))
            rw [if_pos ⟨hui, ie⟩]
        refine (sum_le_sum pt).trans ?_
        rw [sum_add_distrib, sum_comm]
        refine add_le_add ?_ (sum_le_sum fun u hu => ?_)
        · rw [← sum_filter]
          exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
            fun i hi _ => xnn i (mem_filter.1 hi).1
        · have ue : u ∈ t e := (mem_erase.1 hu).2
          have mem : e ∈ A.filter fun i => u ∈ t i := mem_filter.2 ⟨heA, ue⟩
          have : load t A x u - x e = ∑ i ∈ (A.filter fun i => u ∈ t i).erase e, x i := by
            rw [sum_erase_eq_sub mem]; rfl
          rw [this, ← sum_filter]
          refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i hi _ =>
            xnn i (mem_filter.1 (mem_of_mem_erase hi)).1
          obtain ⟨hiN, hu', ie⟩ := mem_filter.1 hi
          exact mem_erase.2 ⟨ie, mem_filter.2 ⟨(mem_filter.1 hiN).1, hu'⟩⟩
      have c2 : ((t e).erase v).card = 2 := by rw [card_erase_of_mem hve, ht e]
      have others : ∑ u ∈ (t e).erase v, (load t A x u - x e) ≤ ∑ _u ∈ (t e).erase v, (1 - x e) :=
        sum_le_sum fun u _ => by
          have := fx.le u
          rw [loadA] at this
          linarith
      rw [sum_const, c2, nsmul_eq_mul] at others
      push_cast at others
      linarith
    have lt : S'.card < n := by
      rw [← hn]
      refine card_lt_card ⟨filter_subset _ _, fun k => ?_⟩
      have := (mem_filter.1 (k heS)).2
      exact (ne e).ne_empty (disjoint_self_iff_empty _ |>.1 this)
    have f' : Feas t S' x := by
      refine ⟨fun i hi => fx.nn i (mem_filter.1 hi).1, fun u => ?_⟩
      refine le_trans ?_ (fx.le u)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (filter_subset _ _))
        fun i hi _ => fx.nn i (mem_filter.1 hi).1
    obtain ⟨M, hMS, hM, hb⟩ := ih _ lt S' x f' rfl
    have eM : e ∉ M := fun k => by
      have := (mem_filter.1 (hMS k)).2
      exact (ne e).ne_empty (disjoint_self_iff_empty _ |>.1 this)
    refine ⟨insert e M, insert_subset heS (hMS.trans (filter_subset _ _)), ?_, ?_⟩
    · rw [coe_insert]
      refine hM.insert fun j hj _ => ?_
      exact (mem_filter.1 (hMS hj)).2.symm
    · have total : ∑ i ∈ A, x i ≤ ∑ i ∈ N, x i + ∑ i ∈ S', x i := by
        rw [← sum_filter_add_sum_filter_not A (fun i => ¬ Disjoint (t i) (t e))]
        refine add_le_add le_rfl ?_
        refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_)
          fun i hi _ => fx.nn i (mem_filter.1 hi).1
        obtain ⟨hiA, hd⟩ := mem_filter.1 hi
        exact mem_filter.2 ⟨(mem_filter.1 hiA).1, not_not.1 hd⟩
      rw [card_insert_of_notMem eM]
      push_cast
      linarith

end FurediProof

/-- **Füredi's theorem** for 3-uniform multi-hypergraphs. -/
theorem furedi_three : Furedi := by
  intro ι _ _ t ht w hw hl
  obtain ⟨M, _, hM, h⟩ := FurediProof.round t ht Finset.univ w
    ⟨fun i _ => hw i, fun v => hl v⟩
  exact ⟨M, hM, h⟩

namespace HypergraphK

/-- `θ₃,₇ ≤ 67/294`, now conditional only on the Henning–Yeo 6-uniform bound. -/
theorem theta37_le_of_HY (hHY : HY_Thm9_consequence) : sSup ratios37 ≤ 67 / 294 :=
  theta37_le hHY furedi_three

end HypergraphK
