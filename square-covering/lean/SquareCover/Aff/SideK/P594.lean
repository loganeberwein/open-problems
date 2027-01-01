import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1709 : run (boxS T true true) 60 5013504 8552448 294912 294912 24576 32768 0x1030e7040c39e041c107904c1381304e7040c39c1030e78107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1710 : run (boxS T true true) 60 5013504 9142272 294912 294912 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1711 : run (boxS T true true) 60 5603328 8552448 294912 294912 24576 32768 0x1030e7040c39e041c107904c1381304e7040c39c1030e78107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
