import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1136 : run (boxS T true true) 60 9105408 4386816 36864 36864 18432 19456 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1137 : run (boxS T true true) 60 9105408 4386816 36864 36864 19456 20480 0x107041e041c107904c1381304e7041c1078107041e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1138 : run (boxS T true true) 60 8921088 4202496 73728 73728 20480 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1139 : run (boxS T true true) 60 8884224 4313088 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
