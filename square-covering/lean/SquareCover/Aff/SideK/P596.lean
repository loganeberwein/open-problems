import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1715 : run (boxS T true true) 60 6193152 9142272 294912 294912 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1716 : run (boxS T true true) 60 6782976 8552448 294912 294912 24576 32768 0x10c3830e70430e0c39e041c107904c1381304e70430e0c39c10830e78107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
