import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1583 : run (boxS T true true) 60 7372800 884736 294912 294912 24576 32768 0x30e041c1079041c1078107041e70c380701e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1584 : run (boxS T true true) 60 7962624 294912 294912 294912 24576 32768 0x107041e041c107904c138107041e7041c1078107041e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1585 : run (boxS T true true) 60 7962624 884736 294912 294912 24576 32768 0x701e041c1079041c1078107041e701c38107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
