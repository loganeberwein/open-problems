import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1447 : run (boxS T true true) 60 9363456 4644864 73728 73728 32768 34816 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1448 : run (boxS T true true) 60 9363456 4644864 73728 73728 34816 36864 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1449 : run (boxS T true true) 60 9216000 4497408 73728 73728 36864 40960 0x1304e04c1390704c1381304e41e04c1078107041e4039c107041e041c10790830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
