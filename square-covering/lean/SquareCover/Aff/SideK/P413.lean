import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1190 : run (boxS T true true) 60 8957952 4497408 36864 73728 22528 24576 0x107041e041c10790240701e01c1079c0901c078107041e7830e0c39041c1078107041e70c3830e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1191 : run (boxS T true true) 60 8921088 4644864 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
