import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p118 : run (boxS T true false) 60 1474560 3670016 294912 524288 16384 24576 0x4c138107041e701304e041c1079e0c3813041e430e0c39c30e041c10790c3813041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p119 : run (boxS T true false) 60 2064384 3670016 294912 524288 16384 24576 0x24c09381304e70093024e04c1079e0c3830e420c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p120 : run (boxS T true false) 60 2654208 3670016 294912 524288 16384 24576 0x30e4c0c39381304e700c393024e04c139e030e40c39c0e0c39030e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
