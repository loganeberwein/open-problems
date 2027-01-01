import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1015 : run (boxS T true true) 60 8589312 4386816 36864 36864 17408 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1016 : run (boxS T true true) 60 8663040 4313088 36864 36864 16384 18432 0x1304e041c107907041c1078107041e41e041c1078107041e40c39c107041e041c1079030e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
