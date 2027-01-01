import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1521 : run (boxS T true true) 60 8994816 4276224 147456 147456 57344 65536 0x107041e041c09079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1522 : run (boxS T true true) 60 8994816 4571136 147456 147456 57344 61440 0x107041e041c10790c381304e7041c107810708241e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1523 : run (boxS T true true) 60 8994816 4571136 147456 147456 61440 65536 0x107041e041c10790c3830e7041c0907810708241e430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
