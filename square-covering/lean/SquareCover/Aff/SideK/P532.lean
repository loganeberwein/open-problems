import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1543 : run (boxS T true true) 60 4866048 8552448 147456 294912 16384 24576 0x107041e0107041e42041c1079c041c107908107041e7904c138130e04c139070c381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1544 : run (boxS T true true) 60 5160960 8552448 147456 294912 16384 24576 0x107041e0107041e430e041c1079c041c10790c38107041e7904c1381304e04c1390704c1381304e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
