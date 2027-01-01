import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1086 : run (boxS T true true) 60 8773632 4644864 73728 73728 18432 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1087 : run (boxS T true true) 60 8589312 4460544 36864 36864 20480 21504 0x701e01c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1088 : run (boxS T true true) 60 8589312 4460544 36864 36864 21504 22528 0x701e01c079041c1078107041e701c107807041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1089 : run (boxS T true true) 60 8589312 4534272 36864 36864 20480 22528 0x107041e0409c10279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
