import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p728 : run (boxS T true true) 60 884736 4128768 294912 589824 24576 32768 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e041c1078107041e41c107041e041c107907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p729 : run (boxS T true true) 60 1769472 2949120 589824 589824 24576 32768 0xe (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p730 : run (boxS T true true) 60 1474560 4128768 294912 589824 24576 32768 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e04c1381304e41c13041e04c107907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
