import Hypergraph5.Target4Sup

/-!
# Three conjectures of Henning and Yeo at uniformity five

M. A. Henning and A. Yeo, *Transversals in regular uniform hypergraphs*, J. Graph Theory 105
(2024), Conjectures 12, 13 and 19, each at `k = 5`.
-/

namespace Hypergraph

/-- Conjecture 12 at `k = 5`: `Δ ≤ 3` implies `τ ≤ n/5 + m/6`. -/
theorem west_bound_five (H : Hypergraph) (hΔ : H.maxDeg ≤ 3) :
    30 * H.τ ≤ 6 * H.V.card + 5 * H.E.card := by
  have h1 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 3 :=
    Finset.sum_le_sum fun x hx => (Finset.le_sup (f := H.deg) hx).trans hΔ
  rw [sum_deg, Finset.sum_const, smul_eq_mul] at h1
  have h2 := H.theorem1
  omega

/-- Conjecture 13 at `k = 5`: a 3-regular 5-uniform hypergraph has `τ ≤ 3n/10`. -/
theorem conjecture13_five (H : Hypergraph) (h3 : ∀ v ∈ H.V, H.deg v = 3) :
    10 * H.τ ≤ 3 * H.V.card :=
  H.corollary2 h3

/-- Conjecture 19 at `k = 5`: a 4-regular 5-uniform hypergraph has `τ ≤ 12n/35`. -/
theorem conjecture19_five (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v = 4) :
    35 * H.τ ≤ 12 * H.V.card :=
  H.fourRegular h4

/-! ## Edge multisets

The paper's hypergraphs have a finite *multiset* of edges. Repeated edges do not change the
transversals and only increase `m` and the degrees. -/

/-- the simple hypergraph underlying a multiset of 5-edges -/
def ofMultiset (V : Finset ℕ) (E : Multiset (Finset ℕ)) (hsub : ∀ e ∈ E, e ⊆ V)
    (h5 : ∀ e ∈ E, e.card = 5) : Hypergraph where
  V := V
  E := E.toFinset
  subset e he := hsub e (Multiset.mem_toFinset.1 he)
  uniform e he := h5 e (Multiset.mem_toFinset.1 he)

/-- Conjecture 12 at `k = 5`, edge multisets -/
theorem west_bound_five_multi (V : Finset ℕ) (E : Multiset (Finset ℕ))
    (hsub : ∀ e ∈ E, e ⊆ V) (h5 : ∀ e ∈ E, e.card = 5)
    (hΔ : ∀ v ∈ V, E.countP (fun e => v ∈ e) ≤ 3) :
    ∃ T ⊆ V, (∀ e ∈ E, (e ∩ T).Nonempty) ∧ 30 * T.card ≤ 6 * V.card + 5 * E.card := by
  set H := ofMultiset V E hsub h5 with hH
  have hdeg : H.maxDeg ≤ 3 := by
    refine Finset.sup_le fun v hv => le_trans ?_ (hΔ v hv)
    change (E.toFinset.filter fun e => v ∈ e).card ≤ _
    rw [Multiset.countP_eq_card_filter, ← Multiset.toFinset_filter]
    exact Multiset.toFinset_card_le _
  obtain ⟨T, hT, hc⟩ := H.exists_minT
  refine ⟨T, hT.1, fun e he => hT.2 e (Multiset.mem_toFinset.2 he), ?_⟩
  have h1 := west_bound_five H hdeg
  have h2 : H.E.card ≤ E.card := Multiset.toFinset_card_le E
  have h3 : H.V.card = V.card := rfl
  omega

/-- Conjecture 13 at `k = 5`, edge multisets -/
theorem conjecture13_five_multi (V : Finset ℕ) (E : Multiset (Finset ℕ))
    (hsub : ∀ e ∈ E, e ⊆ V) (h5 : ∀ e ∈ E, e.card = 5)
    (h3 : ∀ v ∈ V, E.countP (fun e => v ∈ e) = 3) :
    ∃ T ⊆ V, (∀ e ∈ E, (e ∩ T).Nonempty) ∧ 10 * T.card ≤ 3 * V.card := by
  obtain ⟨T, hT, hc, hb⟩ := west_bound_five_multi V E hsub h5 fun v hv => (h3 v hv).le
  refine ⟨T, hT, hc, ?_⟩
  have hsum : ∀ F : Multiset (Finset ℕ), (∀ e ∈ F, e ⊆ V) → (∀ e ∈ F, e.card = 5) →
      ∑ v ∈ V, F.countP (fun e => v ∈ e) = 5 * F.card := by
    intro F
    induction F using Multiset.induction_on with
    | empty => simp
    | cons a F ih =>
      intro hs h5'
      have ha : (V.filter fun v => v ∈ a).card = 5 := by
        rw [Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.2 (hs a (Multiset.mem_cons_self _ _))]
        exact h5' a (Multiset.mem_cons_self _ _)
      simp only [Multiset.countP_cons, Finset.sum_add_distrib]
      rw [ih (fun e he => hs e (Multiset.mem_cons_of_mem he))
          (fun e he => h5' e (Multiset.mem_cons_of_mem he)), ← Finset.card_filter, ha,
        Multiset.card_cons]
      omega
  have := hsum E hsub h5
  rw [Finset.sum_congr rfl h3, Finset.sum_const, smul_eq_mul] at this
  omega

end Hypergraph
