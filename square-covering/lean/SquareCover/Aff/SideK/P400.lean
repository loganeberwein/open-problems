import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1153 : run (boxS T true true) 60 9105408 4349952 36864 73728 22528 24576 0x30e04c1390704c1381304e41e04c1381304e41c1304e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1154 : run (boxS T true true) 60 8884224 4460544 36864 36864 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1155 : run (boxS T true true) 60 8884224 4460544 36864 36864 17408 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
