import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1722 : run (boxS T true true) 60 7962624 6488064 294912 589824 24576 32768 0x20908270107810708421e40702409e02409c210879e0824209c10702409e02409c9041c20908278090801e70e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1723 : run (boxS T true true) 60 8404992 5013504 147456 294912 24576 32768 0x1072040c9c079041c8041c90c810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1724 : run (boxS T true true) 60 8626176 4792320 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c810701e41072041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
