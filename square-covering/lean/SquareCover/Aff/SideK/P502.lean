import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1450 : run (boxS T true true) 60 9216000 4644864 73728 73728 36864 38912 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1451 : run (boxS T true true) 60 9216000 4644864 73728 73728 38912 40960 0x701e041c1079041c1078107041e701c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1452 : run (boxS T true true) 60 9363456 4497408 73728 73728 36864 40960 0x30e04c139070c1381304e41e04c13813041e41c1304e041c1079079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
