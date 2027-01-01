import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1638 : run (boxS T true true) 60 9216000 4939776 73728 73728 20480 24576 0xc3901c078107041e70830e40701e041c1079e01c078107041e4107041e041c1079c0701e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1639 : run (boxS T true true) 60 9363456 4792320 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
