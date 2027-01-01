import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p272 : run (boxS T true false) 60 2064384 3670016 294912 524288 16384 24576 0x41c1078107041e701070241e041c21079e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p273 : run (boxS T true false) 60 2654208 3670016 294912 524288 16384 24576 0x41c1078107041e70107041e041c1079e0c3830e40e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p274 : run (boxS T true false) 60 3244032 3670016 294912 524288 16384 24576 0x41c1078107041e70107041e041c1079e0c3830e409c30e0c390827b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
