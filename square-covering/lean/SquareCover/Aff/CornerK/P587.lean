import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1577 : run (boxS T true true) 60 6193152 589824 294912 589824 24576 32768 0x20901c07830e70240701e0c9e04c13810704e430e041c079c1304e04c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1578 : run (boxS T true true) 60 6782976 589824 294912 589824 24576 32768 0x30e0c3901c078107041e70830e40701e01c079e041c1078107041e4107041e041c1079c0704e041c1079041c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
