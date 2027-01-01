import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1310 : run (boxS T true true) 60 3833856 7667712 294912 589824 16384 24576 0x1072041c39041c81072704c1381072430e041c9e041c810701e41072041c1079c070e041c9041c107810727b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1311 : run (boxS T true true) 60 4423680 7667712 294912 589824 16384 24576 0xc3907030e41e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
