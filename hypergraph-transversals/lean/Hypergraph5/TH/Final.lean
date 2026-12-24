import Hypergraph5.TH.Reduce
import Mathlib.Tactic.IntervalCases
import Hypergraph5.TH.Data.C12_0_0_4
import Hypergraph5.TH.Data.C12_0_1_2
import Hypergraph5.TH.Data.C12_0_2_0
import Hypergraph5.TH.Data.C12_1_0_1
import Hypergraph5.TH.Data.C13_0_0_9
import Hypergraph5.TH.Data.C13_0_1_7
import Hypergraph5.TH.Data.C13_0_2_5
import Hypergraph5.TH.Data.C13_0_3_3
import Hypergraph5.TH.Data.C13_0_4_1
import Hypergraph5.TH.Data.C13_1_0_6
import Hypergraph5.TH.Data.C13_1_1_4
import Hypergraph5.TH.Data.C13_1_2_2
import Hypergraph5.TH.Data.C13_1_3_0
import Hypergraph5.TH.Data.C13_2_0_3
import Hypergraph5.TH.Data.C13_2_1_1
import Hypergraph5.TH.Data.C13_3_0_0
import Hypergraph5.TH.Data.C14_0_7_0
import Hypergraph5.TH.Data.C14_1_4_3
import Hypergraph5.TH.Data.C14_1_5_1
import Hypergraph5.TH.Data.C14_2_1_6
import Hypergraph5.TH.Data.C14_2_2_4
import Hypergraph5.TH.Data.C14_2_3_2
import Hypergraph5.TH.Data.C14_2_4_0
import Hypergraph5.TH.Data.C14_3_0_5
import Hypergraph5.TH.Data.C14_3_1_3
import Hypergraph5.TH.Data.C14_3_2_1
import Hypergraph5.TH.Data.C14_4_0_2
import Hypergraph5.TH.Data.C14_4_1_0
import Hypergraph5.TH.Data.C15_5_2_0
import Hypergraph5.TH.Data.C15_6_0_1

/-!
`TraceHitting`, and the three bounds that depended on it.  The case list is the one produced by
`scripts/th_gen.py`.
-/

namespace TH

theorem traceHitting : TraceHitting := by
  intro b h12 h15 t hsize hdeg hcov
  by_contra hno
  obtain ⟨n2, n3, n4, hle, h56, h42, ⟨M⟩⟩ :=
    exists_model b h15 t hsize hdeg hcov (if b = 12 then 4 else 5)
      fun Y hY h => hno ⟨Y, hY, h⟩
  have hn2 : n2 ≤ 7 := by omega
  have hn3 : n3 ≤ 7 := by omega
  interval_cases b <;> interval_cases n2 <;> interval_cases n3 <;> (try omega)
  all_goals first
    | (obtain rfl : n4 = 4 := by omega
       exact C12_0_0_4.unsat M)
    | (obtain rfl : n4 = 2 := by omega
       exact C12_0_1_2.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C12_0_2_0.unsat M)
    | (obtain rfl : n4 = 1 := by omega
       exact C12_1_0_1.unsat M)
    | (obtain rfl : n4 = 9 := by omega
       exact C13_0_0_9.unsat M)
    | (obtain rfl : n4 = 7 := by omega
       exact C13_0_1_7.unsat M)
    | (obtain rfl : n4 = 5 := by omega
       exact C13_0_2_5.unsat M)
    | (obtain rfl : n4 = 3 := by omega
       exact C13_0_3_3.unsat M)
    | (obtain rfl : n4 = 1 := by omega
       exact C13_0_4_1.unsat M)
    | (obtain rfl : n4 = 6 := by omega
       exact C13_1_0_6.unsat M)
    | (obtain rfl : n4 = 4 := by omega
       exact C13_1_1_4.unsat M)
    | (obtain rfl : n4 = 2 := by omega
       exact C13_1_2_2.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C13_1_3_0.unsat M)
    | (obtain rfl : n4 = 3 := by omega
       exact C13_2_0_3.unsat M)
    | (obtain rfl : n4 = 1 := by omega
       exact C13_2_1_1.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C13_3_0_0.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C14_0_7_0.unsat M)
    | (obtain rfl : n4 = 3 := by omega
       exact C14_1_4_3.unsat M)
    | (obtain rfl : n4 = 1 := by omega
       exact C14_1_5_1.unsat M)
    | (obtain rfl : n4 = 6 := by omega
       exact C14_2_1_6.unsat M)
    | (obtain rfl : n4 = 4 := by omega
       exact C14_2_2_4.unsat M)
    | (obtain rfl : n4 = 2 := by omega
       exact C14_2_3_2.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C14_2_4_0.unsat M)
    | (obtain rfl : n4 = 5 := by omega
       exact C14_3_0_5.unsat M)
    | (obtain rfl : n4 = 3 := by omega
       exact C14_3_1_3.unsat M)
    | (obtain rfl : n4 = 1 := by omega
       exact C14_3_2_1.unsat M)
    | (obtain rfl : n4 = 2 := by omega
       exact C14_4_0_2.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C14_4_1_0.unsat M)
    | (obtain rfl : n4 = 0 := by omega
       exact C15_5_2_0.unsat M)
    | (obtain rfl : n4 = 1 := by omega
       exact C15_6_0_1.unsat M)

end TH

namespace Hypergraph

/-- `270 τ + n₄ ≤ 45 n + 60 m` for maximum degree at most 4. -/
theorem sharper_unconditional (H : Hypergraph) (h4 : ∀ v ∈ H.V, H.deg v ≤ 4) :
    270 * H.τ + H.n₄ ≤ 45 * H.V.card + 60 * H.E.card :=
  sharper TH.traceHitting H h4

/-- **Theorem E**: `270 τ ≤ 48 n + 55 m`. -/
theorem twoSeventy_unconditional (H : Hypergraph) :
    270 * H.τ ≤ 48 * H.V.card + 55 * H.E.card :=
  twoSeventy TH.traceHitting H

/-- **Theorem E**: `c₅ ≤ 46/243`. -/
theorem twoFortyThree_unconditional (H : Hypergraph) :
    243 * H.τ ≤ 46 * (H.V.card + H.E.card) :=
  twoFortyThree TH.traceHitting H

end Hypergraph
