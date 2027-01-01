import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p828 : run (boxS T true true) 60 3981312 6340608 147456 147456 16384 24576 0x1072041c9041c810727041e041c809027241072024209c9c010279002409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p829 : run (boxS T true true) 60 3686400 6782976 147456 294912 16384 24576 0x201c07908107041e708421e041c1078107241072041c9c107908107041e42041c1079c210781072041c9041c810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
