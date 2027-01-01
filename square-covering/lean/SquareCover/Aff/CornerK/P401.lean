import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1094 : run (boxS T true true) 60 294912 2949120 294912 589824 0 8192 0x41c10790107041e70107810702409e4041e041c090279e0107041e4041c1079c041e041c0902790107810702409e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1095 : run (boxS T true true) 60 884736 2949120 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
