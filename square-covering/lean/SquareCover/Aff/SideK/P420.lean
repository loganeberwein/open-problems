import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1211 : run (boxS T true true) 60 9179136 4386816 36864 36864 18432 19456 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1212 : run (boxS T true true) 60 9179136 4386816 36864 36864 19456 20480 0x107041e041c107904c1381304e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1213 : run (boxS T true true) 60 9252864 4313088 36864 36864 18432 20480 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1214 : run (boxS T true true) 60 9252864 4386816 36864 36864 18432 19456 0x107041e041c107904c138107041e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
