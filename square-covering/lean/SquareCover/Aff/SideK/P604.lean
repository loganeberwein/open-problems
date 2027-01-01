import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1738 : run (boxS T true true) 60 8699904 5455872 147456 147456 28672 32768 0x701e041c1079041c1078107041e7041c810701e41072041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1739 : run (boxS T true true) 60 8699904 5750784 147456 147456 24576 32768 0x108301e70824201c9e0c380701e4107041e041c1079c301e01c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1740 : run (boxS T true true) 60 8921088 4792320 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
