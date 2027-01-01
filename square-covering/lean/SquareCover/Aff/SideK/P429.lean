import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1240 : run (boxS T true true) 60 9179136 4460544 36864 36864 17408 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1241 : run (boxS T true true) 60 9179136 4534272 36864 36864 16384 18432 0x10c380701e7040701e01c079e030e40701e041c1079c20c3901c078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1242 : run (boxS T true true) 60 9252864 4460544 36864 36864 16384 17408 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
