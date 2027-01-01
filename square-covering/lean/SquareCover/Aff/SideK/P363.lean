import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1046 : run (boxS T true true) 60 8589312 4386816 36864 36864 22528 24576 0x107041e041c10790830e7041c81072413204c9e041c1078107041e41304e04c139c1072041c107904c81304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1047 : run (boxS T true true) 60 8663040 4313088 36864 36864 22528 24576 0x13041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
