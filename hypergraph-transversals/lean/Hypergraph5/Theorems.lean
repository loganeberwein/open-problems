import Hypergraph5.Finish

/-!
# Theorem 1 and its corollaries
-/

namespace Hypergraph

/-- **Theorem 1.** Every 5-uniform hypergraph satisfies `18 τ ≤ 3 n + 4 m`. -/
theorem theorem1 (H : Hypergraph) : 18 * H.τ ≤ 3 * H.V.card + 4 * H.E.card := by
  have h := H.Ψ_nonneg
  simp only [Ψ] at h
  omega

/-- **Corollary 1.** If `Δ(H) ≤ 3` then `44 τ ≤ 9 n + 7 m`. -/
theorem corollary1 (H : Hypergraph) (hΔ : H.maxDeg ≤ 3) :
    44 * H.τ ≤ 9 * H.V.card + 7 * H.E.card := by
  have h1 : ∑ x ∈ H.V, H.deg x ≤ ∑ _x ∈ H.V, 3 :=
    Finset.sum_le_sum fun x hx => (Finset.le_sup (f := H.deg) hx).trans hΔ
  rw [sum_deg, Finset.sum_const, smul_eq_mul] at h1
  have h2 := H.theorem1
  omega

/-- **Corollary 2.** If every vertex has degree exactly 3 then `10 τ ≤ 3 n`. -/
theorem corollary2 (H : Hypergraph) (h3 : ∀ v ∈ H.V, H.deg v = 3) :
    10 * H.τ ≤ 3 * H.V.card := by
  have h1 : ∑ x ∈ H.V, H.deg x = ∑ _x ∈ H.V, 3 := Finset.sum_congr rfl h3
  rw [sum_deg, Finset.sum_const, smul_eq_mul] at h1
  have h2 := H.theorem1
  omega

end Hypergraph
