import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4808 : run (boxR T) 60 1245184 983040 65536 65536 368640 376832 0x203900e70383041e40e0c1079e0c38107041e430e0c1079c10704e04c39041c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4809 : run (boxR T) 60 1441792 655360 131072 131072 368640 376832 0x30e0c390c3830e70c3810702409e430e01c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4810 : run (boxR T) 60 1441792 917504 131072 131072 368640 376832 0x30e09070c82421e0c824c2090790c3830e70841c2107809027080e42039e43041e041c2039080e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
