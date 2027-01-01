import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1188 : run (boxS T true true) 60 8884224 4460544 36864 36864 22528 24576 0x203901c078107041e70830e4107041e041c1079e0c3830e4107041e041c1079c30e0c39041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1189 : run (boxS T true true) 60 8884224 4534272 36864 36864 22528 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
