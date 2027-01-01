import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1151 : run (boxS T true true) 60 9105408 4386816 36864 36864 20480 22528 0x107041e041c107907041c1078107041e4039e041c1078107041e430e04c139c107041e041c107904c1381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1152 : run (boxS T true true) 60 9031680 4349952 36864 73728 22528 24576 0x1304e04c1390704c1381304e41e04c138107041e41c1304e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
