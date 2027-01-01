import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1375 : run (boxS T true true) 60 9252864 4497408 36864 73728 24576 26624 0x107041e041c10790430e0c39c10c3830e7810c380701e704301e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1376 : run (boxS T true true) 60 9216000 4497408 73728 73728 26624 28672 0x107041e041c1079041c10781030e7040e0c39e7041c1078107041e4107041e0430e0c39c10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
