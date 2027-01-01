import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1011 : run (boxS T true true) 60 8404992 4571136 147456 147456 20480 24576 0x107201c8107241072041c9c10790324041c9c0781072041c9041c810727041e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1012 : run (boxS T true true) 60 8626176 4202496 73728 73728 16384 20480 0x1304e04c1390704c1381304e41e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
