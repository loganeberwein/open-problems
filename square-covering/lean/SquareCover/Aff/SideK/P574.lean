import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1657 : run (boxS T true true) 60 8699904 6045696 147456 147456 20480 24576 0x1c07901c078107041e700701e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1658 : run (boxS T true true) 60 8699904 6340608 147456 147456 16384 24576 0x107041e0c38107041e4107041e041c1079c30e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1659 : run (boxS T true true) 60 8552448 6782976 294912 294912 16384 24576 0x107041e041c1079041c10780900701e702401c079e7041c801c901072701e41072010724041c9c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
