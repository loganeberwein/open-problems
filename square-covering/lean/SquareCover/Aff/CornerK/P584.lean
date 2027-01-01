import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1567 : run (boxS T true true) 60 7372800 4128768 294912 589824 16384 24576 0x30e0c3904c1381304e70c3830e430e0c39e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1568 : run (boxS T true true) 60 7962624 4128768 294912 589824 16384 24576 0x3041e041c20907904c20390780907082409e70c3830e41304e04c139e01078107041e4041e04c1079c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1569 : run (boxS T true true) 60 8847360 2949120 589824 589824 16384 24576 0x902702409e030e420c39c0c390830e7b02409c0902780c390830e7030e420c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
