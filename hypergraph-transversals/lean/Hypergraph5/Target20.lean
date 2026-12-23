import Hypergraph5.Target19
import Hypergraph5.LemmaE
import Mathlib.Tactic.IntervalCases

/-!
# Target 20: `270 τ ≤ 48 n + 55 m`, conditional on a finite trace-hitting fact
-/

/-- The finite fact about the traces of the edges on a 14-clique: `b` traces on 14 points, each of
size 2 to 5, every point in exactly 4, every two points in a common trace. Then 4 points meet all
traces when `b = 12`, and 5 points when `13 ≤ b ≤ 15`.

**Not proved in Lean.** A SAT solver (cadical) reports all four cases unsatisfiable, but its proofs
(tens to hundreds of MB) are far too large to check in the kernel. -/
def TraceHitting : Prop :=
  ∀ b : ℕ, 12 ≤ b → b ≤ 15 → ∀ t : Fin b → Finset (Fin 14),
    (∀ i, 2 ≤ (t i).card ∧ (t i).card ≤ 5) →
    (∀ p, (Finset.univ.filter fun i => p ∈ t i).card = 4) →
    (∀ p q, p ≠ q → ∃ i, p ∈ t i ∧ q ∈ t i) →
    ∃ Y : Finset (Fin 14), Y.card ≤ (if b = 12 then 4 else 5) ∧ ∀ i, ∃ p ∈ Y, p ∈ t i

namespace Hypergraph

open Finset

variable {H : Hypergraph}

/-- `W` is a set of 14 degree-4 vertices, any two of which lie in a common edge -/
structure Clique14 (H : Hypergraph) (W : Finset ℕ) : Prop where
  sub : W ⊆ H.V.filter fun v => H.deg v = 4
  card : W.card = 14
  linked : ∀ u ∈ W, ∀ w ∈ W, u ≠ w → H.Linked u w

/-- the edges meeting `W` -/
def meeting (H : Hypergraph) (W : Finset ℕ) : Finset (Finset ℕ) :=
  H.E.filter fun e => ¬ Disjoint e W

namespace Clique14

variable {W : Finset ℕ} (c : H.Clique14 W)
include c

theorem filter_meeting {p : ℕ} (hp : p ∈ W) :
    (H.meeting W).filter (fun e => p ∈ e ∩ W) = H.E.filter fun e => p ∈ e := by
  ext e
  simp only [meeting, mem_filter, mem_inter]
  exact ⟨fun h => ⟨h.1.1, h.2.1⟩, fun h => ⟨⟨h.1, not_disjoint_iff.2 ⟨p, h.2, hp⟩⟩, h.2, hp⟩⟩

theorem point_four {p : ℕ} (hp : p ∈ W) :
    ((H.meeting W).filter fun e => p ∈ e ∩ W).card = 4 := by
  rw [c.filter_meeting hp]; exact (mem_filter.1 (c.sub hp)).2

/-- the trace sizes through a point add up to at least 17 -/
theorem through {p : ℕ} (hp : p ∈ W) :
    17 ≤ ∑ e ∈ H.E.filter (fun e => p ∈ e), (e ∩ W).card := by
  have h1 : W.erase p ⊆ (H.E.filter fun e => p ∈ e).biUnion fun e => (e ∩ W).erase p := by
    intro w hw
    obtain ⟨hwp, hwW⟩ := mem_erase.1 hw
    obtain ⟨e, he, hpe, hwe⟩ := c.linked p hp w hwW hwp.symm
    exact mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, hpe⟩, mem_erase.2 ⟨hwp, mem_inter.2 ⟨hwe, hwW⟩⟩⟩
  have h2 := (card_le_card h1).trans card_biUnion_le
  have h3 : ∑ e ∈ H.E.filter (fun e => p ∈ e), (((e ∩ W).erase p).card + 1)
      = ∑ e ∈ H.E.filter (fun e => p ∈ e), (e ∩ W).card :=
    sum_congr rfl fun e he =>
      card_erase_add_one (mem_inter.2 ⟨(mem_filter.1 he).2, hp⟩)
  have h4 : (H.E.filter fun e => p ∈ e).card = 4 := (mem_filter.1 (c.sub hp)).2
  rw [sum_add_distrib, sum_const, h4, smul_eq_mul] at h3
  rw [card_erase_of_mem hp, c.card] at h2
  omega

theorem trace_ge_two {e : Finset ℕ} (he : e ∈ H.meeting W) : 2 ≤ (e ∩ W).card := by
  obtain ⟨heE, hd⟩ := mem_filter.1 he
  obtain ⟨p, hpe, hpW⟩ := not_disjoint_iff.1 hd
  have hmem : e ∈ H.E.filter (fun e => p ∈ e) := mem_filter.2 ⟨heE, hpe⟩
  have h1 := c.through hpW
  rw [← add_sum_erase _ _ hmem] at h1
  have h2 : ∑ f ∈ (H.E.filter fun e => p ∈ e).erase e, (f ∩ W).card ≤ 3 * 5 := by
    have h3 : ((H.E.filter fun e => p ∈ e).erase e).card = 3 := by
      rw [card_erase_of_mem hmem, show (H.E.filter fun e => p ∈ e).card = 4 from
        (mem_filter.1 (c.sub hpW)).2]
    have h4 := sum_le_card_nsmul ((H.E.filter fun e => p ∈ e).erase e) (fun f => (f ∩ W).card) 5
      fun f hf => (card_le_card inter_subset_left).trans
        (H.uniform f (mem_filter.1 (mem_of_mem_erase hf)).1).le
    rwa [h3, smul_eq_mul] at h4
  omega

theorem sum_traces : ∑ e ∈ H.meeting W, (e ∩ W).card = 56 := by
  have h1 : ∑ e ∈ H.meeting W, (e ∩ W).card = ∑ e ∈ H.E, (W ∩ e).card := by
    refine (sum_filter_of_ne fun e _ h => ?_).trans (sum_congr rfl fun e _ => by rw [inter_comm])
    intro hd
    rw [disjoint_iff_inter_eq_empty.1 hd, card_empty] at h
    exact h rfl
  have h2 : ∑ p ∈ W, H.deg p = 4 * W.card := by
    rw [sum_congr rfl fun p hp => (mem_filter.1 (c.sub hp)).2, sum_const, smul_eq_mul, mul_comm]
  rw [h1, ← H.sum_deg_eq, h2, c.card]

theorem card_meeting : 12 ≤ (H.meeting W).card ∧ (H.meeting W).card ≤ 15 := by
  have h56 := c.sum_traces
  have h5 : ∀ e ∈ H.meeting W, (e ∩ W).card ≤ 5 := fun e he =>
    (card_le_card inter_subset_left).trans (H.uniform e (mem_filter.1 he).1).le
  constructor
  · have := sum_le_card_nsmul _ _ 5 h5
    rw [h56, smul_eq_mul] at this
    omega
  have hsq : 238 ≤ ∑ e ∈ H.meeting W, (e ∩ W).card * (e ∩ W).card := by
    have h1 : ∑ p ∈ W, ∑ e ∈ H.E.filter (fun e => p ∈ e), (e ∩ W).card
        = ∑ e ∈ H.meeting W, (e ∩ W).card * (e ∩ W).card := by
      rw [sum_congr rfl fun p hp => by rw [← c.filter_meeting hp, sum_filter]]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, filter_mem_eq_inter,
        inter_eq_right.2 (inter_subset_right (s₁ := e))]
    have h2 := card_nsmul_le_sum W _ 17 fun p hp => c.through hp
    rwa [c.card, smul_eq_mul, h1] at h2
  have h7 : ∑ e ∈ H.meeting W, ((e ∩ W).card * (e ∩ W).card + 10)
      ≤ ∑ e ∈ H.meeting W, 7 * (e ∩ W).card := by
    refine sum_le_sum fun e he => ?_
    have h2 := c.trace_ge_two he
    have h3 := h5 e he
    generalize (e ∩ W).card = s at h2 h3 ⊢
    interval_cases s <;> omega
  rw [sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum, h56] at h7
  omega

/-- the hitting fact applied to the traces on `W` -/
theorem hitting (hT : TraceHitting) :
    ∃ Y ⊆ W, Y.card ≤ (if (H.meeting W).card = 12 then 4 else 5) ∧
      ∀ e ∈ H.meeting W, (e ∩ Y).Nonempty := by
  set B := H.meeting W with hB
  have eW : Fin 14 ≃ W := (W.equivFinOfCardEq c.card).symm
  have eB : Fin B.card ≃ B := B.equivFin.symm
  let t : Fin B.card → Finset (Fin 14) := fun i => univ.filter fun p => (eW p : ℕ) ∈ (eB i : Finset ℕ)
  have ht : ∀ i p, p ∈ t i ↔ (eW p : ℕ) ∈ (eB i : Finset ℕ) := fun i p => by simp [t]
  have htc : ∀ i, (t i).card = ((eB i : Finset ℕ) ∩ W).card := by
    intro i
    refine card_bij (fun p _ => (eW p : ℕ)) (fun p hp => ?_) (fun p _ q _ h => ?_) (fun w hw => ?_)
    · exact mem_inter.2 ⟨(ht i p).1 hp, (eW p).2⟩
    · exact eW.injective (Subtype.ext h)
    · obtain ⟨h1, h2⟩ := mem_inter.1 hw
      refine ⟨eW.symm ⟨w, h2⟩, (ht i _).2 (by simpa using h1), by simp⟩
  obtain ⟨Y, hY, hhit⟩ := hT B.card c.card_meeting.1 c.card_meeting.2 t
    (fun i => by
      rw [htc i]
      exact ⟨c.trace_ge_two (eB i).2, (card_le_card inter_subset_left).trans
        (H.uniform _ (mem_filter.1 (eB i).2).1).le⟩)
    (fun p => by
      have hp : (eW p : ℕ) ∈ W := (eW p).2
      rw [← c.point_four hp]
      refine card_bij (fun i _ => (eB i : Finset ℕ)) (fun i hi => ?_) (fun i _ j _ h => ?_)
        (fun e he => ?_)
      · exact mem_filter.2 ⟨(eB i).2, mem_inter.2 ⟨(ht i p).1 (mem_filter.1 hi).2, hp⟩⟩
      · exact eB.injective (Subtype.ext h)
      · obtain ⟨heB, hpe⟩ := mem_filter.1 he
        refine ⟨eB.symm ⟨e, heB⟩, mem_filter.2 ⟨mem_univ _, (ht _ p).2 ?_⟩, by simp⟩
        simpa using (mem_inter.1 hpe).1)
    (fun p q hpq => by
      have hne : (eW p : ℕ) ≠ (eW q : ℕ) := fun h => hpq (eW.injective (Subtype.ext h))
      obtain ⟨e, he, h1, h2⟩ := c.linked _ (eW p).2 _ (eW q).2 hne
      have heB : e ∈ B := mem_filter.2 ⟨he, not_disjoint_iff.2 ⟨_, h1, (eW p).2⟩⟩
      exact ⟨eB.symm ⟨e, heB⟩, (ht _ p).2 (by simpa using h1), (ht _ q).2 (by simpa using h2)⟩)
  refine ⟨Y.image fun p => (eW p : ℕ), fun w hw => ?_, card_image_le.trans hY, fun e he => ?_⟩
  · obtain ⟨p, _, rfl⟩ := mem_image.1 hw
    exact (eW p).2
  · obtain ⟨p, hpY, hpt⟩ := hhit (eB.symm ⟨e, he⟩)
    refine ⟨eW p, mem_inter.2 ⟨?_, mem_image_of_mem _ hpY⟩⟩
    simpa using (ht _ p).1 hpt

end Clique14

/-- **the reduction**: if there is no 14-clique of degree-4 vertices, Lemma E finishes -/
theorem sharper_of_no_clique (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) (hW : ∀ W, ¬ H.Clique14 W) :
    270 * H.τ + H.n₄ ≤ 45 * H.V.card + 60 * H.E.card := by
  classical
  set D := H.V.filter (fun v => H.deg v = 4) with hD
  let G : SimpleGraph D :=
    { Adj := fun a b => a ≠ b ∧ H.Linked a b
      symm := ⟨fun a b h => ⟨h.1.symm, by
        obtain ⟨e, he, ha, hb⟩ := h.2; exact ⟨e, he, hb, ha⟩⟩⟩
      loopless := ⟨fun a h => h.1 rfl⟩ }
  have hΔ : ∀ a, G.degree a ≤ 16 := by
    intro a
    have ha := (mem_filter.1 a.2).2
    have h1 : (G.neighborFinset a).image Subtype.val
        ⊆ (H.E.filter fun e => (a : ℕ) ∈ e).biUnion fun e => e.erase a := by
      intro w hw
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
      rw [SimpleGraph.mem_neighborFinset] at hb
      obtain ⟨hne, e, he, hae, hbe⟩ := hb
      exact mem_biUnion.2 ⟨e, mem_filter.2 ⟨he, hae⟩,
        mem_erase.2 ⟨fun h => hne (Subtype.ext h.symm), hbe⟩⟩
    have h2 := (card_le_card h1).trans (card_biUnion_le_card_mul _ _ 4 fun e he => by
      rw [card_erase_of_mem (mem_filter.1 he).2, H.uniform e (mem_filter.1 he).1])
    rw [card_image_of_injective _ Subtype.val_injective,
      SimpleGraph.card_neighborFinset_eq_degree] at h2
    have h3 : (H.E.filter fun e => (a : ℕ) ∈ e).card = 4 := ha
    omega
  have hω : G.CliqueFree (13 + 1) := by
    intro U hU
    refine hW (U.image Subtype.val) ⟨fun w hw => ?_, ?_, fun u hu w hw huw => ?_⟩
    · obtain ⟨a, _, rfl⟩ := mem_image.1 hw; exact a.2
    · rw [card_image_of_injective _ Subtype.val_injective, hU.card_eq]
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 hu
      obtain ⟨b, hb, rfl⟩ := mem_image.1 hw
      exact (hU.isClique ha hb fun h => huw (h ▸ rfl)).2
  obtain ⟨S, hS, hcard⟩ := LemmaE.lemmaE G 16 13 hΔ hω
  set X := S.image Subtype.val with hX
  have hXc : X.card = S.card := card_image_of_injective _ Subtype.val_injective
  have hXD : X ⊆ D := by
    intro w hw
    obtain ⟨a, _, rfl⟩ := mem_image.1 hw; exact a.2
  have hind : H.Indep X := by
    intro x hx y hy e he hxe hye
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx
    obtain ⟨b, hb, rfl⟩ := mem_image.1 hy
    by_contra h
    exact hS a ha b hb ⟨fun hab => h (hab ▸ rfl), e, he, hxe, hye⟩
  have h1 := eighteen_of_indep4 hXD hind
  have h2 : Fintype.card D = H.n₄ := by rw [Fintype.card_coe]; rfl
  omega

/-- **Target 20**, strong form for `Δ ≤ 4`: `18 τ ≤ 3 n + 4 m − n₄ / 15` -/
theorem sharper (hT : TraceHitting) (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    270 * H.τ + H.n₄ ≤ 45 * H.V.card + 60 * H.E.card := by
  induction hn : H.V.card using Nat.strong_induction_on generalizing H with
  | _ s ih =>
    subst hn
    by_cases hW : ∃ W, H.Clique14 W
    swap
    · push Not at hW
      exact sharper_of_no_clique h4 hW
    obtain ⟨W, c⟩ := hW
    obtain ⟨Y, hYW, hYc, hhit⟩ := c.hitting hT
    have hWV : W ⊆ H.V := c.sub.trans (filter_subset _ _)
    have hV : (H.delSet W).V.card + 14 = H.V.card := by
      rw [← c.card]; exact card_sdiff_add_card_eq_card hWV
    have hE : (H.delSet W).E.card + (H.meeting W).card = H.E.card :=
      card_filter_add_card_filter_not (s := H.E) fun e => Disjoint e W
    have hdeg : ∀ v ∈ (H.delSet W).V, (H.delSet W).deg v ≤ 4 := fun v hv =>
      (card_le_card (filter_subset_filter _ (filter_subset _ _))).trans
        (h4 v (mem_sdiff.1 hv).1)
    have hτ : H.τ ≤ (H.delSet W).τ + Y.card := by
      obtain ⟨T, hTr, hc⟩ := (H.delSet W).exists_minT
      have h : H.IsTransversal (T ∪ Y) := by
        refine ⟨union_subset (hTr.1.trans sdiff_subset) (hYW.trans hWV), fun e he => ?_⟩
        by_cases hd : Disjoint e W
        · exact (hTr.2 e (mem_filter.2 ⟨he, hd⟩)).mono (inter_subset_inter_left subset_union_left)
        · exact (hhit e (mem_filter.2 ⟨he, hd⟩)).mono (inter_subset_inter_left subset_union_right)
      exact (τ_le h).trans (hc ▸ card_union_le _ _)
    have hn4 : H.n₄ + 56 ≤ (H.delSet W).n₄ + 14 + 5 * (H.meeting W).card := by
      set O := (H.meeting W).biUnion fun e => e \ W with hO
      have h1 : O.card + 56 ≤ 5 * (H.meeting W).card := by
        have h2 : ∑ e ∈ H.meeting W, ((e \ W).card + (e ∩ W).card)
            = 5 * (H.meeting W).card := by
          rw [sum_congr rfl fun e (he : e ∈ H.meeting W) => (card_sdiff_add_card_inter e W).trans
            (H.uniform e (mem_filter.1 he).1), sum_const, smul_eq_mul, mul_comm]
        rw [sum_add_distrib, c.sum_traces] at h2
        have h3 : O.card ≤ ∑ e ∈ H.meeting W, (e \ W).card := card_biUnion_le
        omega
      have h4' : H.V.filter (fun v => H.deg v = 4)
          ⊆ W ∪ O ∪ (H.delSet W).V.filter (fun v => (H.delSet W).deg v = 4) := by
        intro v hv
        obtain ⟨hvV, hv4⟩ := mem_filter.1 hv
        rw [mem_union, mem_union]
        by_cases hvW : v ∈ W
        · exact Or.inl (Or.inl hvW)
        by_cases hvO : v ∈ O
        · exact Or.inl (Or.inr hvO)
        refine Or.inr (mem_filter.2 ⟨mem_sdiff.2 ⟨hvV, hvW⟩, ?_⟩)
        have : (H.delSet W).E.filter (fun e => v ∈ e) = H.E.filter (fun e => v ∈ e) := by
          ext e
          simp only [delSet, mem_filter]
          refine ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, ?_⟩, h.2⟩⟩
          by_contra hd
          exact hvO (mem_biUnion.2 ⟨e, mem_filter.2 ⟨h.1, hd⟩, mem_sdiff.2 ⟨h.2, hvW⟩⟩)
        unfold deg
        rw [this]; exact hv4
      have h5 := (card_le_card h4').trans ((card_union_le _ _).trans
        (Nat.add_le_add_right (card_union_le _ _) _))
      rw [c.card] at h5
      unfold n₄
      omega
    have h6 := ih _ (by omega) (H.delSet W) hdeg rfl
    have h7 := c.card_meeting
    split at hYc <;> omega

theorem twoSeventy_D₃ (hT : TraceHitting) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    270 * H.τ + H.D₃ ≤ 48 * H.V.card + 55 * H.E.card := by
  have h1 := sharper hT H h4
  have h2 := five_mul_card_E_add_D₃ h4
  omega

/-- **Theorem E** -/
theorem twoSeventy (hT : TraceHitting) (H : Hypergraph) :
    270 * H.τ ≤ 48 * H.V.card + 55 * H.E.card :=
  induct_delV 270 48 55 (by omega) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun G _ h4 => by have := twoSeventy_D₃ hT h4; omega) H trivial

/-- **Theorem E**: `c₅ ≤ 46/243` -/
theorem twoFortyThree (hT : TraceHitting) (H : Hypergraph) :
    243 * H.τ ≤ 46 * (H.V.card + H.E.card) := by
  rw [Nat.mul_add]
  refine induct_delV 243 46 46 (by omega) (fun _ => True) (fun _ _ _ _ => trivial)
    (fun G _ h4 => ?_) H trivial
  have h1 := twoSeventy_D₃ hT h4
  have h2 : 5 * G.E.card ≤ 4 * G.V.card := by
    rw [← G.sum_deg, mul_comm 4, ← smul_eq_mul]
    exact sum_le_card_nsmul _ _ 4 h4
  omega

end Hypergraph
