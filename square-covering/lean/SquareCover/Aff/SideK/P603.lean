import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1735 : run (boxS T true true) 60 8699904 5160960 147456 147456 28672 32768 0x107041e041c1079041c1078107041e7041c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1736 : run (boxS T true true) 60 8404992 5603328 147456 294912 24576 32768 0x1072041c9041c810727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1737 : run (boxS T true true) 60 8699904 5455872 147456 147456 24576 28672 0x107041e041c1079041c1078107041e7041c10781070409e4107041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
