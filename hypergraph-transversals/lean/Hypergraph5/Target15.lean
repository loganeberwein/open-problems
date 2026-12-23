import Hypergraph5.Uniform
import Mathlib.Data.List.GetD

/-!
# Target 15: for every odd `k ≥ 5`, a 3-regular `k`-uniform hypergraph with `2 k τ = 3 n`
-/

namespace HypergraphK

/-- the ten base triples -/
def baseTriples : List (List ℕ) :=
  [[2,4,6], [2,3,6], [1,2,5], [1,3,6], [1,2,4], [4,5,6], [1,3,4], [2,3,5], [3,4,5], [1,5,6]]

/-- the block of four triples that is repeated -/
def extraTriples : List (List ℕ) := [[2,4,6], [1,2,5], [1,3,6], [3,4,5]]

/-- the base triples followed by `j` copies of the block -/
def oddTriples (j : ℕ) : List (List ℕ) :=
  baseTriples ++ (List.replicate j extraTriples).flatten

/-- the edge with label `ℓ` -/
def oddEdge (j ℓ : ℕ) : Finset ℕ :=
  (Finset.range (10 + 4 * j)).filter (fun i => ℓ ∈ (oddTriples j).getD i [])

theorem length_oddTriples (j : ℕ) : (oddTriples j).length = 10 + 4 * j := by
  simp [oddTriples, baseTriples, extraTriples]
  omega

/-- counting positions is counting list entries -/
theorem card_filter_getD (p : List ℕ → Prop) [DecidablePred p] (l : List (List ℕ)) :
    ((Finset.range l.length).filter (fun i => p (l.getD i []))).card
      = l.countP (fun t => decide (p t)) := by
  induction l using List.reverseRecOn with
  | nil => simp
  | append_singleton l a ih =>
    have h1 : (Finset.range l.length).filter (fun i => p ((l ++ [a]).getD i []))
        = (Finset.range l.length).filter (fun i => p (l.getD i [])) := by
      refine Finset.filter_congr fun i hi => ?_
      rw [List.getD_append _ _ _ _ (Finset.mem_range.1 hi)]
    have h2 : (l ++ [a]).getD l.length [] = a := by
      rw [List.getD_append_right _ _ _ _ (le_refl _)]; simp
    rw [List.length_append, List.length_singleton, Finset.range_add_one, Finset.filter_insert,
      h1, h2, List.countP_append, ← ih]
    by_cases h : p a
    · rw [if_pos h, Finset.card_insert_of_notMem (by simp)]
      simp [h]
    · rw [if_neg h]
      simp [h]

theorem card_oddEdge (j : ℕ) {ℓ : ℕ} (hℓ : ℓ ∈ Finset.Icc 1 6) :
    (oddEdge j ℓ).card = 5 + 2 * j := by
  have hbase : baseTriples.countP (fun t => decide (ℓ ∈ t)) = 5 := by
    have : ∀ ℓ ∈ Finset.Icc 1 6, baseTriples.countP (fun t => decide (ℓ ∈ t)) = 5 := by decide
    exact this ℓ hℓ
  have hextra : extraTriples.countP (fun t => decide (ℓ ∈ t)) = 2 := by
    have : ∀ ℓ ∈ Finset.Icc 1 6, extraTriples.countP (fun t => decide (ℓ ∈ t)) = 2 := by decide
    exact this ℓ hℓ
  have hrep : ∀ i, (List.replicate i extraTriples).flatten.countP (fun t => decide (ℓ ∈ t))
      = 2 * i := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [List.replicate_succ, List.flatten_cons, List.countP_append, ih, hextra]
      omega
  unfold oddEdge
  rw [← length_oddTriples j, card_filter_getD (fun t => ℓ ∈ t), oddTriples, List.countP_append,
    hbase, hrep]

/-- the hypergraph `Fodd j`, which is `(5 + 2j)`-uniform -/
def Fodd (j : ℕ) : HypergraphK (5 + 2 * j) where
  V := Finset.range (10 + 4 * j)
  E := (Finset.Icc 1 6).image (oddEdge j)
  subset e he := by
    obtain ⟨ℓ, _, rfl⟩ := Finset.mem_image.1 he
    exact Finset.filter_subset _ _
  uniform e he := by
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 he
    exact card_oddEdge j hℓ

theorem getD_oddTriples_base (j : ℕ) {i : ℕ} (hi : i < 10) :
    (oddTriples j).getD i [] = baseTriples.getD i [] :=
  List.getD_append _ _ _ _ hi

/-- every vertex carries one of the base triples -/
theorem getD_oddTriples_mem (j : ℕ) {i : ℕ} (hi : i < 10 + 4 * j) :
    (oddTriples j).getD i [] ∈ baseTriples := by
  have hi' : i < (oddTriples j).length := by rw [length_oddTriples]; exact hi
  rw [List.getD_eq_getElem _ _ hi']
  have h := List.getElem_mem hi'
  generalize (oddTriples j)[i] = t at h ⊢
  rcases List.mem_append.1 h with h | h
  · exact h
  · obtain ⟨l, hl, ht⟩ := List.mem_flatten.1 h
    rw [(List.mem_replicate.1 hl).2] at ht
    have : ∀ t ∈ extraTriples, t ∈ baseTriples := by decide
    exact this t ht

theorem mem_oddEdge {j ℓ i : ℕ} :
    i ∈ oddEdge j ℓ ↔ i < 10 + 4 * j ∧ ℓ ∈ (oddTriples j).getD i [] := by
  rw [oddEdge, Finset.mem_filter, Finset.mem_range]

theorem oddEdge_injOn (j : ℕ) : Set.InjOn (oddEdge j) (Finset.Icc 1 6) := by
  intro a ha b hb h
  have key : ∀ a ∈ Finset.Icc 1 6, ∀ b ∈ Finset.Icc 1 6,
      (∀ i < 10, (a ∈ baseTriples.getD i [] ↔ b ∈ baseTriples.getD i [])) → a = b := by
    decide
  refine key a ha b hb fun i hi => ?_
  have := Finset.ext_iff.1 h i
  rw [mem_oddEdge, mem_oddEdge, getD_oddTriples_base j hi] at this
  have hlt : i < 10 + 4 * j := by omega
  simpa only [hlt, true_and] using this

theorem Fodd_card_V (j : ℕ) : (Fodd j).V.card = 10 + 4 * j := Finset.card_range _

theorem Fodd_card_E (j : ℕ) : (Fodd j).E.card = 6 := by
  show ((Finset.Icc 1 6).image (oddEdge j)).card = 6
  rw [Finset.card_image_of_injOn (oddEdge_injOn j)]
  rfl

theorem Fodd_uniform (j : ℕ) : ∀ e ∈ (Fodd j).E, e.card = 5 + 2 * j := (Fodd j).uniform

theorem Fodd_regular (j : ℕ) : (Fodd j).IsRegular 3 := by
  intro v hv
  have hv' : v < 10 + 4 * j := Finset.mem_range.1 hv
  have h : (Fodd j).E.filter (fun e => v ∈ e)
      = ((Finset.Icc 1 6).filter (fun ℓ => ℓ ∈ (oddTriples j).getD v [])).image (oddEdge j) := by
    show ((Finset.Icc 1 6).image (oddEdge j)).filter (fun e => v ∈ e) = _
    rw [Finset.filter_image]
    congr 1
    exact Finset.filter_congr fun ℓ _ => by rw [mem_oddEdge]; exact and_iff_right hv'
  unfold deg
  rw [h, Finset.card_image_of_injOn
    ((oddEdge_injOn j).mono (Finset.coe_subset.2 (Finset.filter_subset _ _)))]
  have : ∀ t ∈ baseTriples, ((Finset.Icc 1 6).filter (fun ℓ => ℓ ∈ t)).card = 3 := by decide
  exact this _ (getD_oddTriples_mem j hv')

/-- a lower bound on `τ` from: every pair of vertices is missed by some edge -/
theorem three_le_of_pairs {k : ℕ} (H : HypergraphK k) (hk : 0 < k) (hV : H.V.Nonempty)
    (h : ∀ a ∈ H.V, ∀ b ∈ H.V, ∃ e ∈ H.E, a ∉ e ∧ b ∉ e) : 3 ≤ H.τ := by
  have htr : ∀ T, H.IsTransversal T → 3 ≤ T.card := by
    intro T hT
    by_contra hc
    obtain ⟨v, hv⟩ := hV
    obtain ⟨a, ha, b, hb, hsub⟩ : ∃ a ∈ H.V, ∃ b ∈ H.V, T ⊆ {a, b} := by
      rcases T.eq_empty_or_nonempty with h0 | ⟨a, ha⟩
      · exact ⟨v, hv, v, hv, by simp [h0]⟩
      have h1 := Finset.card_erase_add_one ha
      rcases (T.erase a).eq_empty_or_nonempty with h0 | ⟨b, hb⟩
      · refine ⟨a, hT.1 ha, a, hT.1 ha, fun x hx => ?_⟩
        by_cases hxa : x = a
        · simp [hxa]
        · have := Finset.mem_erase.2 ⟨hxa, hx⟩
          rw [h0] at this
          simp at this
      · refine ⟨a, hT.1 ha, b, hT.1 (Finset.mem_of_mem_erase hb), fun x hx => ?_⟩
        by_cases hxa : x = a
        · simp [hxa]
        have h2 : (T.erase a).card ≤ 1 := by omega
        have := Finset.card_le_one.1 h2 x (Finset.mem_erase.2 ⟨hxa, hx⟩) b hb
        simp [this]
    obtain ⟨e, he, hae, hbe⟩ := h a ha b hb
    obtain ⟨x, hx⟩ := hT.2 e he
    obtain ⟨hxe, hxT⟩ := Finset.mem_inter.1 hx
    rcases Finset.mem_insert.1 (hsub hxT) with h' | h'
    · exact hae (h' ▸ hxe)
    · exact hbe (Finset.mem_singleton.1 h' ▸ hxe)
  refine Finset.le_min' _ _ _ fun t ht => ?_
  rcases Finset.mem_insert.1 ht with h' | h'
  · subst h'
    refine htr _ ⟨Finset.Subset.refl _, fun e he => ?_⟩
    rw [Finset.inter_eq_left.2 (H.subset e he), ← Finset.card_pos, H.uniform e he]
    exact hk
  · obtain ⟨T, hT, hc⟩ := Finset.mem_image.1 h'
    rw [transversals, Finset.mem_filter] at hT
    exact hc ▸ htr T hT.2

/-- an explicit transversal with three vertices -/
theorem Fodd_transversal (j : ℕ) : (Fodd j).IsTransversal {4, 3, 5} := by
  constructor
  · intro x hx
    rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx
    exact Finset.mem_range.2 (by omega)
  · intro e he
    obtain ⟨ℓ, hℓ, rfl⟩ := Finset.mem_image.1 he
    have key : ∀ ℓ ∈ Finset.Icc 1 6, ℓ ∈ baseTriples.getD 4 [] ∨ ℓ ∈ baseTriples.getD 3 [] ∨
        ℓ ∈ baseTriples.getD 5 [] := by decide
    have mk : ∀ v < 10, v ∈ ({4, 3, 5} : Finset ℕ) → ℓ ∈ baseTriples.getD v [] →
        (oddEdge j ℓ ∩ {4, 3, 5}).Nonempty := fun v hv hvT hmem =>
      ⟨v, Finset.mem_inter.2 ⟨mem_oddEdge.2 ⟨by omega, by
        rw [getD_oddTriples_base j hv]; exact hmem⟩, hvT⟩⟩
    rcases key ℓ hℓ with h | h | h
    · exact mk 4 (by omega) (by decide) h
    · exact mk 3 (by omega) (by decide) h
    · exact mk 5 (by omega) (by decide) h

/-- two vertices never carry complementary triples -/
theorem Fodd_pairs (j : ℕ) : ∀ a ∈ (Fodd j).V, ∀ b ∈ (Fodd j).V,
    ∃ e ∈ (Fodd j).E, a ∉ e ∧ b ∉ e := by
  intro a ha b hb
  have key : ∀ s ∈ baseTriples, ∀ t ∈ baseTriples, ∃ ℓ ∈ Finset.Icc 1 6, ℓ ∉ s ∧ ℓ ∉ t := by
    decide
  obtain ⟨ℓ, hℓ, h1, h2⟩ := key _ (getD_oddTriples_mem j (Finset.mem_range.1 ha))
    _ (getD_oddTriples_mem j (Finset.mem_range.1 hb))
  exact ⟨oddEdge j ℓ, Finset.mem_image_of_mem _ hℓ,
    fun h => h1 (mem_oddEdge.1 h).2, fun h => h2 (mem_oddEdge.1 h).2⟩

theorem Fodd_τ (j : ℕ) : (Fodd j).τ = 3 := by
  refine le_antisymm ?_ (three_le_of_pairs _ (by omega)
    ⟨0, Finset.mem_range.2 (by omega)⟩ (Fodd_pairs j))
  have h : (Fodd j).τ ≤ ({4, 3, 5} : Finset ℕ).card := by
    refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ ?_))
    rw [transversals, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨(Fodd_transversal j).1, Fodd_transversal j⟩
  exact h

/-- the bound `τ ≤ 3n/(2k)` is attained: `2 k τ = 3 n` -/
theorem Fodd_sharp (j : ℕ) : 2 * (5 + 2 * j) * (Fodd j).τ = 3 * (Fodd j).V.card := by
  rw [Fodd_τ, Fodd_card_V]; omega

/-- **Target 15.** For every odd `k ≥ 5` there is a 3-regular `k`-uniform hypergraph with
`2 k τ = 3 n`. -/
theorem sharp_every_odd (k : ℕ) (hk : 5 ≤ k) (hodd : Odd k) :
    ∃ H : HypergraphK k, H.V.Nonempty ∧ H.E.card = 6 ∧ H.IsRegular 3 ∧ H.τ = 3 ∧
      2 * k * H.τ = 3 * H.V.card := by
  obtain ⟨t, ht⟩ := hodd
  obtain ⟨j, rfl⟩ : ∃ j, k = 5 + 2 * j := ⟨t - 2, by omega⟩
  exact ⟨Fodd j, ⟨0, Finset.mem_range.2 (by omega)⟩, Fodd_card_E j, Fodd_regular j, Fodd_τ j,
    Fodd_sharp j⟩

/-- sanity check of the case `j = 1` (`k = 7`, `n = 14`), by `decide` -/
theorem Fodd_one_check :
    (Fodd 1).V.card = 14 ∧ (Fodd 1).E.card = 6 ∧ (∀ e ∈ (Fodd 1).E, e.card = 7) ∧
      (∀ v ∈ (Fodd 1).V, (Fodd 1).deg v = 3) ∧ (Fodd 1).IsTransversal {4, 3, 5} ∧
      (∀ a ∈ (Fodd 1).V, ∀ b ∈ (Fodd 1).V, ∃ e ∈ (Fodd 1).E, a ∉ e ∧ b ∉ e) := by
  decide

theorem Fodd_one_τ : (Fodd 1).τ = 3 := by
  obtain ⟨_, _, _, _, hT, hp⟩ := Fodd_one_check
  refine le_antisymm ?_ (three_le_of_pairs _ (by omega) ⟨0, by decide⟩ hp)
  refine Finset.min'_le _ _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨{4, 3, 5}, ?_, by decide⟩))
  rw [transversals, Finset.mem_filter, Finset.mem_powerset]
  exact ⟨hT.1, hT⟩

end HypergraphK
