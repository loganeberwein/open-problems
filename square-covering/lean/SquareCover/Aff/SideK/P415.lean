import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1196 : run (boxS T true true) 60 9105408 4460544 36864 36864 20480 21504 0x30e01c079041c1078107041e70c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1197 : run (boxS T true true) 60 9105408 4460544 36864 36864 21504 22528 0x30e0c39041c1078107041e70c3830e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1198 : run (boxS T true true) 60 9105408 4534272 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
