import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1575 : run (boxS T true true) 60 8404992 4866048 147456 147456 20480 24576 0x1072040c9c9041c8041c901072701e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1576 : run (boxS T true true) 60 8404992 5160960 147456 147456 16384 24576 0x1072041c9041c810727041e00724041c9c82090c80727041e4041c901c81072701e041c8107241072041c9c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1577 : run (boxS T true true) 60 8626176 4792320 73728 73728 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
