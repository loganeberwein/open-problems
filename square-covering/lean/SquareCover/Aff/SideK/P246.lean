import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p711 : run (boxS T true true) 60 2654208 4128768 294912 589824 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e04c1381304e41c1304e04c13907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p712 : run (boxS T true true) 60 3244032 4128768 294912 589824 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e04c1381304e41c1304e04c13907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
