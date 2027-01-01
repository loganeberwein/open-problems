import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p543 : run (boxS T true false) 60 4792320 3735552 73728 65536 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p544 : run (boxS T true false) 60 4792320 3735552 73728 65536 22528 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p545 : run (boxS T true false) 60 4792320 3866624 73728 65536 20480 24576 0x701e01c079c01c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
