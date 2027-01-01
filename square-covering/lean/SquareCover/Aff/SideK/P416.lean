import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1199 : run (boxS T true true) 60 9031680 4497408 36864 73728 22528 24576 0x107041e041c1079040701e01c079c0901c0780701e7820c39041c1078107041e703830e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1200 : run (boxS T true true) 60 9105408 4497408 36864 73728 22528 24576 0x107041e041c1079040701e01c079c101c0780701e7820c3901c078107041e70830e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
