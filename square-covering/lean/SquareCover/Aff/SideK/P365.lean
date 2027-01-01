import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1052 : run (boxS T true true) 60 8736768 4386816 36864 36864 21504 22528 0x107041e041c107904c1381304e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1053 : run (boxS T true true) 60 8810496 4313088 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1054 : run (boxS T true true) 60 8810496 4386816 36864 36864 20480 21504 0x107041e041c107904c138107041e7041c1078107041e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1055 : run (boxS T true true) 60 8810496 4386816 36864 36864 21504 22528 0x107041e041c107904c1381304e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
