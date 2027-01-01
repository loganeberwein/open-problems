import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p744 : run (boxS T true true) 60 3686400 4571136 147456 147456 24576 32768 0x1e0107901078041e70c81072410721e01078107041e407041e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p745 : run (boxS T true true) 60 3981312 4423680 147456 294912 24576 32768 0x107041e041c1079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p746 : run (boxS T true true) 60 4423680 3833856 294912 294912 24576 32768 0xc3907020907830c81304e409e42039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p747 : run (boxS T true true) 60 4276224 4276224 147456 147456 24576 32768 0x10701078041e407041e01c1079e041c041e00908279009c1027808270824209e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
