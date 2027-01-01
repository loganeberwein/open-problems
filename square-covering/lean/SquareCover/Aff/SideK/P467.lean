import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1352 : run (boxS T true true) 60 8957952 4497408 36864 73728 24576 26624 0x107041e041c1079040701e01c079c101c0780701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1353 : run (boxS T true true) 60 8884224 4497408 36864 73728 26624 28672 0x107041e041c10790430e0c39c10c3830e7810c380701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1354 : run (boxS T true true) 60 8957952 4497408 36864 73728 26624 28672 0x107041e041c10790430e0c39c10c3830e7810c38301e70430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
