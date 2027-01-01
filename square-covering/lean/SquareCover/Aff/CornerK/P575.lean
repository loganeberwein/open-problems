import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1541 : run (boxS T true true) 60 5603328 589824 294912 589824 16384 24576 0x10827041e041c10780701e430e01c079c107041e01c0790c380701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1542 : run (boxS T true true) 60 5308416 1769472 589824 589824 16384 24576 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1543 : run (boxS T true true) 60 6193152 589824 294912 589824 16384 24576 0x30e0c3901c381070e70832430e0c39e041c1078107041e4107041e041c1079c107041e01c079041c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
