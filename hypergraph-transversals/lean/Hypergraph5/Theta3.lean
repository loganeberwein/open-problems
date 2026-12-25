import Hypergraph5.UniformCritical

/-!
# Splitting at a vertex, for `k`-uniform hypergraphs

First steps towards `6 τ ≤ n + m` (6-uniform, `Δ ≤ 3`): the splitting identities and the
"forced apart" lemma, for every `k ≥ 1`.
-/

namespace HypergraphK

variable {k : ℕ} [NeZero k] {H K : HypergraphK k} {v : ℕ}

/-- `D(H) = 3n - km`. -/
def defect (H : HypergraphK k) : ℤ := 3 * (H.V.card : ℤ) - k * H.E.card

/-- `D` is additive over the components. -/
theorem sum_defect (K : HypergraphK k) : ∑ C ∈ K.comps, (K.restrict C).defect = K.defect := by
  have hP := K.isPartition_comps
  have hV : ∑ C ∈ K.comps, ((K.restrict C).V.card : ℤ) = K.V.card := by
    exact_mod_cast hP.sum_card_V
  have hE : ∑ C ∈ K.comps, ((K.restrict C).E.card : ℤ) = K.E.card := by
    exact_mod_cast hP.sum_card_E
  simp only [defect, Finset.sum_sub_distrib, ← Finset.mul_sum, hV, hE]

/-- The defect of the hypergraph `K` obtained from a setup: `D(K) = D(H) - 3 + k |N|`,
where `N = E(H) \ E(K)` is the set of constraints. -/
theorem defect_setup (s : H.Setup v K) (hv : v ∈ H.V) :
    K.defect = H.defect - 3 + k * (H.E \ K.E).card := by
  have h1 : K.V.card + 1 = H.V.card := by
    rw [s.V_eq]; exact Finset.card_erase_add_one hv
  have h2 : (H.E \ K.E).card + K.E.card = H.E.card :=
    Finset.card_sdiff_add_card_eq_card s.E_sub_H
  unfold defect
  rw [← h1, ← h2]
  push_cast
  ring

/-- **Lemma 3.** If `m = 2τ - 1`, then the number of constraints is one more than the number of
components of `K` with an edge, and each such component again has `m = 2τ - 1`. -/
theorem split (hcon : H.Connected) (hc : H.Critical) (hm : H.E.card + 1 = 2 * H.τ)
    (s : H.Setup v K) (hv : ∃ e ∈ H.E, v ∈ e) [DecidablePred K.Big] :
    (H.E \ K.E).card = (K.comps.filter K.Big).card + 1 ∧
      ∀ C ∈ K.comps.filter K.Big,
        (K.restrict C).E.card + 1 = 2 * (K.restrict C).τ := by
  obtain ⟨e, he, hve⟩ := hv
  have heK : e ∉ K.E := fun h => (Finset.mem_filter.1 (s.E_sub h)).2 hve
  have hsplit : (H.E \ K.E).card + K.E.card = H.E.card :=
    Finset.card_sdiff_add_card_eq_card s.E_sub_H
  have hpos : 0 < (H.E \ K.E).card := Finset.card_pos.2 ⟨e, Finset.mem_sdiff.2 ⟨he, heK⟩⟩
  have hcomp : ∀ C ∈ K.comps.filter K.Big,
      2 * (K.restrict C).τ ≤ (K.restrict C).E.card + 1 := fun C hC => by
    have hC' := (Finset.mem_filter.1 hC).1
    exact lemmaC _ (connected_restrict hC') (critical_restrict s.crit hC')
  have hp : (K.comps.filter K.Big).card + 1 ≤ (H.E \ K.E).card := by
    rcases (K.comps.filter K.Big).eq_empty_or_nonempty with h | h
    · rw [h, Finset.card_empty]; omega
    · exact (lemmaB s hcon hc (Finset.filter_subset _ _)
        (fun C hC => (Finset.mem_filter.1 hC).2) h).trans
        (Finset.card_le_card (Finset.filter_subset _ _))
  have hsum : ∑ C ∈ K.comps.filter K.Big, ((K.restrict C).E.card + 1)
      = K.E.card + (K.comps.filter K.Big).card := by
    rw [Finset.sum_add_distrib, K.sum_big_E, Finset.sum_const, smul_eq_mul, mul_one]
  have htau : ∑ C ∈ K.comps.filter K.Big, 2 * (K.restrict C).τ = 2 * K.τ := by
    rw [← Finset.mul_sum, K.sum_big_τ]
  have hle := Finset.sum_le_sum hcomp
  rw [hsum, htau] at hle
  have := s.tau
  refine ⟨by omega, fun C hC => ?_⟩
  have heq : ∑ C ∈ K.comps.filter K.Big, 2 * (K.restrict C).τ
      = ∑ C ∈ K.comps.filter K.Big, ((K.restrict C).E.card + 1) := by
    rw [hsum, htau]; omega
  exact ((Finset.sum_eq_sum_iff_of_le hcomp).1 heq C hC).symm

/-- **Lemma 4 (a).** Let `C` be a component with an edge and let `f`, `g` be constraints. If the
other components can be matched to constraints other than `f`, `g` so that all of those are met
(each by the component assigned to it), then no minimum transversal of `C` meets both `f` and `g`. -/
theorem forced_apart (s : H.Setup v K) {C : Finset ℕ} (hC : C ∈ K.comps) {f g : Finset ℕ}
    (σ : Finset ℕ → Finset ℕ) [DecidablePred K.Big]
    (hσ : ∀ h ∈ H.E \ K.E, h ≠ f → h ≠ g →
      ∃ D ∈ K.comps.filter K.Big, D ≠ C ∧ σ D = h ∧ (h ∩ D).Nonempty)
    {Q : Finset ℕ} (hQ : (K.restrict C).MinT Q) (hf : (f ∩ Q).Nonempty)
    (hg : (g ∩ Q).Nonempty) : False := by
  classical
  have hex : ∀ D ∈ K.comps, ∃ T, (K.restrict D).MinT T ∧
      (D = C → T = Q) ∧ (D ≠ C → K.Big D → (σ D ∩ D).Nonempty → (σ D ∩ T).Nonempty) := by
    intro D hD
    by_cases hDC : D = C
    · exact ⟨Q, hDC ▸ hQ, fun _ => rfl, fun h => absurd hDC h⟩
    by_cases hb : K.Big D ∧ (σ D ∩ D).Nonempty
    · obtain ⟨hbig, w, hw⟩ := hb
      obtain ⟨hwσ, hwD⟩ := Finset.mem_inter.1 hw
      obtain ⟨e, he, hwe⟩ := K.exists_edge_of_big hD hbig hwD
      obtain ⟨T, hT, hwT⟩ := lemmaA (critical_restrict s.crit hD) he hwe
      exact ⟨T, hT, fun h => absurd h hDC, fun _ _ _ => ⟨w, Finset.mem_inter.2 ⟨hwσ, hwT⟩⟩⟩
    · obtain ⟨T, hT⟩ := (K.restrict D).exists_minT
      exact ⟨T, hT, fun h => absurd h hDC, fun _ h1 h2 => absurd ⟨h1, h2⟩ hb⟩
  choose! T hT hTC hTσ using hex
  refine s.no_choice hT fun h hh => ?_
  have inC : ∀ h : Finset ℕ, (h ∩ Q).Nonempty → (h ∩ K.comps.biUnion T).Nonempty := by
    rintro h ⟨w, hw⟩
    obtain ⟨hwh, hwQ⟩ := Finset.mem_inter.1 hw
    exact ⟨w, Finset.mem_inter.2 ⟨hwh, Finset.mem_biUnion.2 ⟨C, hC, (hTC C hC rfl) ▸ hwQ⟩⟩⟩
  by_cases h1 : h = f
  · exact h1 ▸ inC f hf
  by_cases h2 : h = g
  · exact h2 ▸ inC g hg
  obtain ⟨D, hD, hDC, hσD, hne⟩ := hσ h hh h1 h2
  obtain ⟨hDm, hbig⟩ := Finset.mem_filter.1 hD
  obtain ⟨w, hw⟩ := hTσ D hDm hDC hbig (by rw [hσD]; exact hne)
  obtain ⟨hwσ, hwT⟩ := Finset.mem_inter.1 hw
  exact ⟨w, Finset.mem_inter.2 ⟨hσD ▸ hwσ, Finset.mem_biUnion.2 ⟨D, hDm, hwT⟩⟩⟩

end HypergraphK
