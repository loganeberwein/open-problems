import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1169 : run (boxS T true true) 60 9031680 4460544 36864 36864 17408 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1170 : run (boxS T true true) 60 9031680 4534272 36864 36864 16384 18432 0x101c0780701e7040701e01c079e0830e4107041e041c1079c20c39041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1171 : run (boxS T true true) 60 9105408 4460544 36864 36864 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
