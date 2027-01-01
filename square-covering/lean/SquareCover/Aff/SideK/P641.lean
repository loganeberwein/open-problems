import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1840 : run (boxS T true true) 60 6782976 8847360 294912 589824 40960 49152 0x9080701e7024201c079e04c138107041e41c1304e041c107907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1841 : run (boxS T true true) 60 7667712 5308416 589824 589824 40960 49152 0x107009e041c090041e7b010780724041e041c9c107832041c9041c8090727041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1842 : run (boxS T true true) 60 7667712 6488064 589824 589824 40960 49152 0x30e01c3b02420079c210782010790827041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1843 : run (boxS T true true) 60 8404992 5013504 147456 294912 40960 49152 0x107 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
