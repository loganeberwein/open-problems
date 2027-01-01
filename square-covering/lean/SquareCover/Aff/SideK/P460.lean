import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1333 : run (boxS T true true) 60 8810496 4497408 36864 73728 26624 28672 0x107041e041c10790430e0c39c10c38301e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1334 : run (boxS T true true) 60 8773632 4644864 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1335 : run (boxS T true true) 60 8773632 4644864 73728 73728 26624 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
