import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p693 : run (boxS T true true) 60 884736 3833856 294912 294912 16384 24576 0x107041e0241c0907907041c107809070241e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p694 : run (boxS T true true) 60 884736 4423680 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p695 : run (boxS T true true) 60 1769472 2949120 589824 589824 16384 24576 0x30e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p696 : run (boxS T true true) 60 1474560 3833856 294912 294912 16384 24576 0x1304e024c0907907041c107809070241e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
