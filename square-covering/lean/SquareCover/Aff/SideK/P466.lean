import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1350 : run (boxS T true true) 60 9068544 4276224 73728 147456 28672 32768 0x30e0c139070c381304e41e04c1381304e41c1304e04c13907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1351 : run (boxS T true true) 60 8884224 4497408 36864 73728 24576 26624 0x107041e041c1079040701e01c079c101c0780701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
