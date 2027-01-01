import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1023 : run (boxS T true true) 60 8663040 4386816 36864 36864 18432 19456 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1024 : run (boxS T true true) 60 8663040 4386816 36864 36864 19456 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1025 : run (boxS T true true) 60 8773632 4202496 73728 73728 16384 20480 0x30e04c139070c1381304e41e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
