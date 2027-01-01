import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1324 : run (boxS T true true) 60 8589312 4497408 36864 73728 24576 26624 0x107041e041c1079010782407041e041c1079c107830e0c39041c1078107041e70324041c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1325 : run (boxS T true true) 60 8663040 4497408 36864 73728 24576 26624 0x107041e041c10790240701e01c079c0901c07807041e7820c39041c1078107041e70830e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
