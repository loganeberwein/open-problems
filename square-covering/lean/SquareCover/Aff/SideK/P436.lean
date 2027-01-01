import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1261 : run (boxS T true true) 60 9326592 4534272 36864 36864 18432 20480 0x107041e0420c39c10830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1262 : run (boxS T true true) 60 9400320 4460544 36864 36864 18432 19456 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1263 : run (boxS T true true) 60 9400320 4460544 36864 36864 19456 20480 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1264 : run (boxS T true true) 60 9400320 4534272 36864 36864 18432 20480 0x107041e040c39c1030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
