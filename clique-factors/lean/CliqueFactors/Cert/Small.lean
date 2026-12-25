import CliqueFactors.Cert.Layout
import CliqueFactors.Cert.K1
import CliqueFactors.Cert.K2

/-!
# The rooted statement for class sizes one and two

The two base cases, from the kernel-checked certificates.
-/

namespace CliqueFactors.Cert

universe u

theorem rooted1 (α : Type u) : RootedFour α 1 := by
  refine rooted_of_noCex (by omega) (by omega) (fun a ha b hb c hc hbc hf => ?_) α
  have f0 := hf 0 (by omega); have f1 := hf 1 (by omega); have f2 := hf 2 (by omega)
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · simp at f0 f1 f2
      · exact K1.BBV.noCex
      · exact K1.BBC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · simp at f0 f1 f2
      · exact K1.BVC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · omega
      · simp at f0 f1 f2
  · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact K1.VBB.noCex
      · simp at f0 f1 f2
      · exact K1.VBC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · simp at f0 f1 f2
      · simp at f0 f1 f2
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · omega
      · simp at f0 f1 f2
  · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact K1.CBB.noCex
      · exact K1.CBV.noCex
      · simp at f0 f1 f2
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · simp at f0 f1 f2
      · simp at f0 f1 f2
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · omega
      · simp at f0 f1 f2

theorem rooted2 (α : Type u) : RootedFour α 2 := by
  refine rooted_of_noCex (by omega) (by omega) (fun a ha b hb c hc hbc hf => ?_) α
  have f0 := hf 0 (by omega); have f1 := hf 1 (by omega); have f2 := hf 2 (by omega)
  obtain rfl | rfl | rfl : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact K2.BBB.noCex
      · exact K2.BBV.noCex
      · exact K2.BBC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · exact K2.BVV.noCex
      · exact K2.BVC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · omega
      · exact K2.BCC.noCex
  · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact K2.VBB.noCex
      · exact K2.VBV.noCex
      · exact K2.VBC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · simp at f0 f1 f2
      · exact K2.VVC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · omega
      · exact K2.VCC.noCex
  · obtain rfl | rfl | rfl : b = 0 ∨ b = 1 ∨ b = 2 := by omega
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · exact K2.CBB.noCex
      · exact K2.CBV.noCex
      · exact K2.CBC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · exact K2.CVV.noCex
      · exact K2.CVC.noCex
    · obtain rfl | rfl | rfl : c = 0 ∨ c = 1 ∨ c = 2 := by omega
      · omega
      · omega
      · simp at f0 f1 f2

end CliqueFactors.Cert
