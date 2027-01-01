import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1411 : run (boxS T true true) 60 8626176 4497408 73728 73728 32768 36864 0x210870e041c10790841c3810704e7041e041c107810702409e4107041e041c32090279c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1412 : run (boxS T true true) 60 8626176 4644864 73728 73728 32768 36864 0x1072041c908421c810701e7041e041c1078107041e4107041e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
