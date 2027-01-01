import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1526 : run (boxS T true true) 60 7962624 3244032 294912 294912 8192 16384 0x130e041c107901c38107041e70c381070e430e041c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1527 : run (boxS T true true) 60 7372800 4128768 294912 589824 8192 16384 0x30e01c079041c1078107041e70c380701e40701e041c1079e032420c9c1027b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1528 : run (boxS T true true) 60 7962624 3833856 294912 294912 8192 16384 0x1070e02409c1079041c38107041e7081070e420c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
