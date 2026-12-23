import Hypergraph5.Target3
import Mathlib.Tactic.FieldSimp
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Target 4: 4-regular hypergraphs
-/

namespace Hypergraph

variable {H : Hypergraph}

theorem deg_restrict {C : Finset ℕ} (hC : H.Closed C) {x : ℕ} (hx : x ∈ C) :
    (H.restrict C).deg x = H.deg x := by
  unfold deg
  congr 1
  ext e
  simp only [Finset.mem_filter, mem_restrict_E]
  exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, hC.sub_of_mem h.1 h.2 hx⟩, h.2⟩⟩

theorem comp_bound_4regular (h : ∀ v ∈ H.V, H.deg v = 4) {C : Finset ℕ} (hC : C ∈ H.comps) :
    1440 * (H.restrict C).τ ≤ 491 * C.card + 5 ∧ 5 ≤ C.card := by
  have hdeg : ∀ x ∈ C, (H.restrict C).deg x = 4 := fun x hx =>
    (deg_restrict (comp_closed hC) hx).trans (h x (comp_subset hC hx))
  have hsum := (H.restrict C).sum_deg
  rw [restrict_V, Finset.sum_congr rfl hdeg, Finset.sum_const, smul_eq_mul] at hsum
  have h2 := theorem2 _ (connected_restrict hC)
  rw [restrict_V] at h2
  refine ⟨by omega, ?_⟩
  obtain ⟨x, hx⟩ := comp_nonempty hC
  have hpos : 0 < (H.restrict C).deg x := by rw [hdeg x hx]; omega
  obtain ⟨e, he⟩ := Finset.card_pos.1 hpos
  have he' := (Finset.mem_filter.1 he).1
  exact (H.restrict C).uniform e he' ▸ Finset.card_le_card ((H.restrict C).subset e he')

/-- `1440 τ ≤ 491 n + 5 c`, with `c` the number of components -/
theorem fourRegular_strong (H : Hypergraph) (h : ∀ v ∈ H.V, H.deg v = 4) :
    1440 * H.τ ≤ 491 * H.V.card + 5 * H.comps.card := by
  have hP := H.isPartition_comps
  have := Finset.sum_le_sum fun C (hC : C ∈ H.comps) => (comp_bound_4regular h hC).1
  rwa [← Finset.mul_sum, hP.sum_τ, Finset.sum_add_distrib, ← Finset.mul_sum, hP.sum_card_V,
    Finset.sum_const, smul_eq_mul, mul_comm H.comps.card] at this

/-- **Corollary (θ₄,₅ ≤ 12/35).** -/
theorem fourRegular (H : Hypergraph) (h : ∀ v ∈ H.V, H.deg v = 4) :
    35 * H.τ ≤ 12 * H.V.card := by
  have hP := H.isPartition_comps
  have : ∀ C ∈ H.comps, 35 * (H.restrict C).τ ≤ 12 * C.card := by
    intro C hC
    have := comp_bound_4regular h hC
    omega
  have := Finset.sum_le_sum this
  rwa [← Finset.mul_sum, ← Finset.mul_sum, hP.sum_τ, hP.sum_card_V] at this

/-- each component has at least 5 vertices -/
theorem five_mul_card_comps_le (h : ∀ v ∈ H.V, H.deg v = 4) :
    5 * H.comps.card ≤ H.V.card := by
  have := Finset.sum_le_sum fun C (hC : C ∈ H.comps) => (comp_bound_4regular h hC).2
  rwa [Finset.sum_const, smul_eq_mul, H.isPartition_comps.sum_card_V, mul_comm] at this

/-- the bound valid for every 4-regular hypergraph, connected or not: `τ / n ≤ 41 / 120` -/
theorem fourRegular_all (H : Hypergraph) (h : ∀ v ∈ H.V, H.deg v = 4) :
    120 * H.τ ≤ 41 * H.V.card := by
  have h1 := H.fourRegular_strong h
  have h2 := five_mul_card_comps_le h
  omega

/-- asymptotic form for connected hypergraphs: `limsup τ / n ≤ 491 / 1440` -/
theorem fourRegular_asymptotic (ε : ℝ) (hε : 0 < ε) :
    ∃ N : ℕ, ∀ H : Hypergraph, H.Connected → (∀ v ∈ H.V, H.deg v = 4) → N ≤ H.V.card →
      (H.τ : ℝ) / H.V.card ≤ 491 / 1440 + ε := by
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / ε)
  refine ⟨N, fun H hcon h hn => ?_⟩
  have h1 := H.fourRegular_strong h
  rw [show H.comps.card = 1 from hcon] at h1
  have hN0 : (0 : ℝ) < N := lt_trans (by positivity) hN
  have hn0 : (0 : ℝ) < H.V.card := lt_of_lt_of_le hN0 (by exact_mod_cast hn)
  have h2 : 1 < ε * H.V.card := by
    have h3 : 1 / ε < H.V.card := lt_of_lt_of_le hN (by exact_mod_cast hn)
    rw [div_lt_iff₀ hε] at h3
    linarith
  have h4 : (1440 : ℝ) * H.τ ≤ 491 * H.V.card + 5 := by exact_mod_cast h1
  rw [div_le_iff₀ hn0]
  nlinarith

end Hypergraph
