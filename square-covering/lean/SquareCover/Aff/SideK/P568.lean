import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1642 : run (boxS T true true) 60 9216000 5087232 73728 73728 16384 20480 0xc3901c078107041e7030e40701e041c1079e01c078107041e4107041e041c1079c0701e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1643 : run (boxS T true true) 60 9216000 5234688 73728 73728 16384 20480 0x107041e04201c079c1080701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
