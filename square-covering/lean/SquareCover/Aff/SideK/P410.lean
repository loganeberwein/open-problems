import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1181 : run (boxS T true true) 60 9068544 4644864 73728 73728 18432 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1182 : run (boxS T true true) 60 8884224 4460544 36864 36864 20480 21504 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1183 : run (boxS T true true) 60 8884224 4460544 36864 36864 21504 22528 0x30e01c079041c1078107041e70c380701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1184 : run (boxS T true true) 60 8884224 4534272 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
