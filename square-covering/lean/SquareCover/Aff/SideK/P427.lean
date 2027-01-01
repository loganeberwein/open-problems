import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1236 : run (boxS T true true) 60 9326592 4349952 36864 73728 20480 22528 0x1304e04c10790704c138107041e41e041c1078107041e409c107041e041c1079030e7904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1237 : run (boxS T true true) 60 9400320 4349952 36864 73728 20480 22528 0x1304e04c1390704c1381304e41e041c1078107041e41c107041e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
