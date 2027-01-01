import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1550 : run (boxS T true true) 60 6488064 4128768 589824 589824 16384 24576 0x30e0c390c3830e70c3830e430e01c079e041c107b0c3830e4301e01c079c20c3901c0780701e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1551 : run (boxS T true true) 60 7372800 294912 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
