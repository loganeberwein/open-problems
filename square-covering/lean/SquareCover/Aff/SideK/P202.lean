import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p588 : run (boxS T true false) 60 7372800 3932160 294912 262144 16384 24576 0x30e41c0c3907810700e409e700c3907030e41e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p589 : run (boxS T true false) 60 7962624 3407872 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p590 : run (boxS T true false) 60 7962624 3932160 294912 262144 16384 24576 0x30e41c0c3907820c9070841e700c3907030e41e0841c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
