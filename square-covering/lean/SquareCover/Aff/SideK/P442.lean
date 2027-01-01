import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1277 : run (boxS T true true) 60 9400320 4460544 36864 36864 20480 22528 0x20c3901c078107041e70830e407041e041c1079e0c3830e4107041e041c1079c30e0c39041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1278 : run (boxS T true true) 60 9400320 4534272 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1279 : run (boxS T true true) 60 9326592 4497408 36864 73728 22528 24576 0x107041e041c1079040701e01c079c101c0780701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
