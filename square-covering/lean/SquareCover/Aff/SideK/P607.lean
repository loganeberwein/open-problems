import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1748 : run (boxS T true true) 60 8921088 4939776 73728 73728 28672 32768 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1749 : run (boxS T true true) 60 9068544 4792320 73728 73728 28672 32768 0x20c39041c1078107041e70830e4107041e041c1079e0c380701e4107041e041c1079c30e01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1750 : run (boxS T true true) 60 9068544 4939776 73728 73728 28672 32768 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1751 : run (boxS T true true) 60 8994816 5160960 147456 147456 24576 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
