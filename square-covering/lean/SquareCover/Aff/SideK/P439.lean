import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1269 : run (boxS T true true) 60 9252864 4460544 36864 36864 20480 22528 0x30e0c39041c1078107041e70c3830e4107041e041c1079e0c380701e4107041e041c1079c30e01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1270 : run (boxS T true true) 60 9252864 4534272 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1271 : run (boxS T true true) 60 9179136 4497408 36864 73728 22528 24576 0x107041e041c1079040701e01c079c101c0780701e780901c078107041e70240701e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
