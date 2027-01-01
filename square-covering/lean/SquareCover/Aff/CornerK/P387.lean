import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1061 : run (boxS T true false) 60 9142272 3407872 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1062 : run (boxS T true false) 60 9142272 3932160 294912 262144 16384 24576 0x30e41c0c3907830e0c39070c3830e41e700c3907030e41e0c3830e41c30e0c39079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
