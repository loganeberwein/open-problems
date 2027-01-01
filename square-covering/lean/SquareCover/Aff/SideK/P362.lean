import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1043 : run (boxS T true true) 60 8663040 4386816 36864 36864 20480 21504 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1044 : run (boxS T true true) 60 8663040 4386816 36864 36864 21504 22528 0x107041e041c107904c1381304e7041c1078107041e41304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1045 : run (boxS T true true) 60 8589312 4313088 36864 36864 22528 24576 0x107041e041c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
