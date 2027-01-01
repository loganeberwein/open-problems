import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1759 : run (boxS T true true) 60 9216000 4792320 73728 73728 28672 32768 0xc3901c078107041e70830e40701e041c1079e0c380701e4107041e041c1079c30e01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1760 : run (boxS T true true) 60 9216000 4939776 73728 73728 28672 32768 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
