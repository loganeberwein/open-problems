import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1065 : run (boxS T true true) 60 8589312 4460544 36864 36864 18432 19456 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1066 : run (boxS T true true) 60 8589312 4460544 36864 36864 19456 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1067 : run (boxS T true true) 60 8589312 4534272 36864 36864 18432 20480 0x10c3830e70430e0c39e0430e01c079c10c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
