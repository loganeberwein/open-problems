import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1215 : run (boxS T true true) 60 9252864 4386816 36864 36864 19456 20480 0x107041e041c107904c1381304e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1216 : run (boxS T true true) 60 9363456 4202496 73728 73728 16384 20480 0x107041e0381304e41c30e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1217 : run (boxS T true true) 60 9326592 4313088 36864 36864 16384 18432 0x3907030e41e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1218 : run (boxS T true true) 60 9326592 4386816 36864 36864 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
