import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1146 : run (boxS T true true) 60 8957952 4349952 36864 73728 22528 24576 0x1304e04c1390704c1381304e41e041c1078107041e41c107041e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1147 : run (boxS T true true) 60 9068544 4202496 73728 73728 20480 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1148 : run (boxS T true true) 60 9031680 4313088 36864 36864 20480 22528 0x13041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
