import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1119 : run (boxS T true true) 60 8884224 4313088 36864 36864 18432 20480 0x107041e0c381304e41c30e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1120 : run (boxS T true true) 60 8884224 4386816 36864 36864 18432 19456 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1121 : run (boxS T true true) 60 8884224 4386816 36864 36864 19456 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1122 : run (boxS T true true) 60 8957952 4313088 36864 36864 18432 20480 0x107041e030e41c0e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
