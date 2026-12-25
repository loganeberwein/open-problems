import CliqueFactors.Cert.Small
import CliqueFactors.Two.AllR

/-!
# `BKT(r, 4)` for every `r ≥ 2`

The rooted statement holds for every class size: sizes one and two are certificates, and
`rootedFour_step` shows that a smallest counterexample cannot be larger. With
`bkt_four_of_rooted` this gives `BKT(r, 4)` for all `r ≥ 2`. The case `r = 3` was obtained
independently by Li and Zhang (arXiv:2612.07708).
-/

namespace CliqueFactors.Cert

universe u

/-- The rooted statement for every class size. -/
theorem rootedFour (α : Type u) (k : ℕ) (hk : 1 ≤ k) : RootedFour α k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases (show k = 1 ∨ k = 2 ∨ 3 ≤ k by omega) with rfl | rfl | h3
    · exact rooted1 α
    · exact rooted2 α
    · exact rootedFour_step k h3 (ih (k - 1) (by omega) (by omega))

/-- **`BKT(r, 4)` for every `r ≥ 2`** (`r = 3`: also Li and Zhang, arXiv:2612.07708). -/
theorem bkt_four {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (r : ℕ)
    (hr : 2 ≤ r) (e : Fin (r * 4) ≃ V) (hmono : Monotone fun i => G.degree (e i))
    (hbkt : BKT G r 4 e) : HasCliqueFactor G r :=
  bkt_four_of_rooted G r hr (rootedFour V r (by omega)) e hmono hbkt

/-- **`BKT(4, 4)`**: the case of 16 vertices. -/
theorem bkt_four_four {V : Type u} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (e : Fin (4 * 4) ≃ V) (hmono : Monotone fun i => G.degree (e i)) (hbkt : BKT G 4 4 e) :
    HasCliqueFactor G 4 :=
  bkt_four G 4 (by omega) e hmono hbkt

end CliqueFactors.Cert
