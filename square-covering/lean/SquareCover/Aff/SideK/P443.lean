import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1280 : run (boxS T true true) 60 9400320 4497408 36864 73728 22528 24576 0x107041e041c1079040701e01c079c101c0780701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1281 : run (boxS T true true) 60 9363456 4644864 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1282 : run (boxS T true true) 60 9363456 4644864 73728 73728 22528 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
