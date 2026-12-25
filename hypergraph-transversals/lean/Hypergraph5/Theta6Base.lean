import Hypergraph5.PairGadget

/-!
# Degree counting and the small cases of `6 τ ≤ n + m`
-/

namespace HypergraphK

variable {k : ℕ} [NeZero k] {H : HypergraphK k}

/-- the degrees add up to `k m` -/
theorem sum_deg_eq_mul (H : HypergraphK k) : ∑ v ∈ H.V, H.deg v = k * H.E.card := by
  classical
  have h1 : ∑ v ∈ H.V, H.deg v = ∑ e ∈ H.E, e.card := by
    simp only [deg, Finset.card_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e he => ?_
    rw [← Finset.card_filter, Finset.filter_mem_eq_inter,
      Finset.inter_eq_right.2 (H.subset e he)]
  rw [h1, Finset.sum_congr rfl H.uniform, Finset.sum_const, smul_eq_mul, mul_comm]

/-- `D(H) = Σ_v (3 - d(v))` -/
theorem defect_eq_sum (H : HypergraphK k) : H.defect = ∑ v ∈ H.V, (3 - (H.deg v : ℤ)) := by
  have h : ∑ v ∈ H.V, (H.deg v : ℤ) = k * H.E.card := by exact_mod_cast H.sum_deg_eq_mul
  rw [Finset.sum_sub_distrib, h, Finset.sum_const, nsmul_eq_mul, defect]
  ring

/-- `D ≥ 0` when `Δ ≤ 3` -/
theorem defect_nonneg (hΔ : ∀ v ∈ H.V, H.deg v ≤ 3) : 0 ≤ H.defect := by
  rw [defect_eq_sum]
  refine Finset.sum_nonneg fun v hv => ?_
  have := hΔ v hv
  omega

/-- a vertex in every edge makes `τ ≤ 1` -/
theorem τ_le_one_of_common {v : ℕ} (hv : v ∈ H.V) (h : ∀ e ∈ H.E, v ∈ e) : H.τ ≤ 1 := by
  have : H.IsTransversal {v} := ⟨Finset.singleton_subset_iff.2 hv, fun e he =>
    ⟨v, Finset.mem_inter.2 ⟨h e he, Finset.mem_singleton_self v⟩⟩⟩
  simpa using τ_le this

/-- one edge: `D ≥ 2k` -/
theorem two_k_le_defect_of_one (hm : H.E.card = 1) : 2 * (k : ℤ) ≤ H.defect := by
  obtain ⟨e, he⟩ := Finset.card_eq_one.1 hm
  have heE : e ∈ H.E := he ▸ Finset.mem_singleton_self e
  have h1 := Finset.card_le_card (H.subset e heE)
  rw [H.uniform e heE] at h1
  unfold defect
  rw [hm]
  push_cast
  omega

/-- three edges and `τ = 2`: no vertex lies in all three, so `2n ≥ 3k` -/
theorem three_edges_card (hm : H.E.card = 3) (hτ : H.τ = 2) : 3 * k ≤ 2 * H.V.card := by
  have h2 : ∀ v ∈ H.V, H.deg v ≤ 2 := fun v hv => by
    by_contra h
    have hall : H.E.filter (fun e => v ∈ e) = H.E :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by unfold deg at h; omega)
    have := τ_le_one_of_common (H := H) hv fun e he => by
      rw [← hall] at he; exact (Finset.mem_filter.1 he).2
    omega
  have h := Finset.sum_le_sum h2
  rw [sum_deg_eq_mul, Finset.sum_const, smul_eq_mul, hm] at h
  omega

end HypergraphK
