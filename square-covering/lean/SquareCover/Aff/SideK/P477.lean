import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1377 : run (boxS T true true) 60 9216000 4644864 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1378 : run (boxS T true true) 60 9216000 4644864 73728 73728 26624 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1379 : run (boxS T true true) 60 9326592 4497408 36864 73728 24576 26624 0x107041e041c10790430e0c39c10c3830e7810c3830e70430e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
