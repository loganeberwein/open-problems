import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1149 : run (boxS T true true) 60 9031680 4386816 36864 36864 20480 22528 0x107041e041c1079030e7041c1078107041e40c39e041c1078107041e41304e04c139c107041e041c107904c1381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1150 : run (boxS T true true) 60 9105408 4313088 36864 36864 20480 22528 0x1304e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
