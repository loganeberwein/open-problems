import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1766 : run (boxS T true true) 60 8994816 5750784 147456 147456 24576 32768 0x1030e70420c39e0c380701e4107041e041c1079c30e01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1767 : run (boxS T true true) 60 9289728 5455872 147456 147456 24576 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1768 : run (boxS T true true) 60 9289728 5455872 147456 147456 28672 32768 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
