import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1238 : run (boxS T true true) 60 9363456 4349952 73728 73728 22528 24576 0x107041e0381304e41c30e04c1390790c381304e7041c03907830e04c1390704c1381304e41e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1239 : run (boxS T true true) 60 9179136 4460544 36864 36864 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
