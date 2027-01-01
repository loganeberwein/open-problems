import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1551 : run (boxS T true true) 60 6045696 8552448 147456 294912 16384 24576 0x107041e0107041e40701e041c1079c041c10790c38107041e79024c09381304e04c1390704c1381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1552 : run (boxS T true true) 60 6340608 8552448 147456 294912 16384 24576 0x107041e08107041e40701e041c1079c2041c107901c078107041e79024c09381304e04c1390704c1381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
