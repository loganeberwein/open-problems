import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1087 : run (boxS T true true) 60 884736 589824 294912 589824 0 8192 0x41c10790270107041e409e040701e00c39c030e79c101c078030e700c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1088 : run (boxS T true true) 60 294912 1769472 294912 589824 0 8192 0x41c10790107041e70107810702409e4041e041c090279e0107041e4041c1079c041e041c0902790107810702409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
