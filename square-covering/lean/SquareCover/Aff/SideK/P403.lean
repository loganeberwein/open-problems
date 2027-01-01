import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1160 : run (boxS T true true) 60 8884224 4460544 36864 36864 18432 19456 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1161 : run (boxS T true true) 60 8884224 4460544 36864 36864 19456 20480 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1162 : run (boxS T true true) 60 8884224 4534272 36864 36864 18432 20480 0x1030e70420c39e0430e0c39c10c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
