import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1761 : run (boxS T true true) 60 9363456 4866048 73728 147456 28672 32768 0x107041e041c10790240701e041c1079c03901c078107041e7830e0c39041c1078107041e70c3830e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1762 : run (boxS T true true) 60 9289728 5160960 147456 147456 24576 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
