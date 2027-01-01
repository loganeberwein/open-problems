import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1547 : run (boxS T true true) 60 5308416 2949120 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1548 : run (boxS T true true) 60 5308416 4128768 589824 589824 16384 24576 0x20c3901c0780701e7030e430e01c39e041c107b030e430e0c39c0c390c3830e78107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1549 : run (boxS T true true) 60 6488064 2949120 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
