import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1586 : run (boxS T true true) 60 7667712 1769472 589824 589824 24576 32768 0x902702409e0830e430e01c079c20c390c38070e7b0409c1027820c390c830e702420c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1587 : run (boxS T true true) 60 8552448 294912 294912 294912 24576 32768 0x107041e041c107904c1381304e7041c1078107041e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1588 : run (boxS T true true) 60 8552448 884736 294912 294912 24576 32768 0x30e041c1079041c1078107041e70c38107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
