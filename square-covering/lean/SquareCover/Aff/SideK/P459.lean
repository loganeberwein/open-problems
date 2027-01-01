import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1331 : run (boxS T true true) 60 8810496 4497408 36864 73728 24576 26624 0x107041e041c1079040701e01c079c101c0780701e780901c0780701e70240701e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1332 : run (boxS T true true) 60 8736768 4497408 36864 73728 26624 28672 0x107041e041c10790430e01c079c10c380701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
