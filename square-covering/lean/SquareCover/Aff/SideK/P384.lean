import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1105 : run (boxS T true true) 60 8736768 4460544 36864 36864 22528 24576 0x30e0c39041c1078107041e70c3830e4107041e041c1079e0c3830e4107041e041c1079c30e0c39041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1106 : run (boxS T true true) 60 8736768 4534272 36864 36864 22528 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
