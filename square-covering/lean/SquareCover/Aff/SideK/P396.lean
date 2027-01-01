import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1144 : run (boxS T true true) 60 8957952 4386816 36864 36864 21504 22528 0x107041e041c10790381304e7041c1078107041e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1145 : run (boxS T true true) 60 8884224 4349952 36864 73728 22528 24576 0x1304e04c10790704c138107041e41e041c1078107041e41c107041e041c1079030e7904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
