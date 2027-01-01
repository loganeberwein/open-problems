import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1712 : run (boxS T true true) 60 5603328 9142272 294912 294912 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1713 : run (boxS T true true) 60 6488064 7667712 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1714 : run (boxS T true true) 60 6193152 8552448 294912 294912 24576 32768 0x1030e7040c39e041c107904c1381304e7040c39c1030e78107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
