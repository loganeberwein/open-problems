import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1129 : run (boxS T true true) 60 3686400 4423680 147456 294912 0 8192 0x41c1079041c107810c38107041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1130 : run (boxS T true true) 60 3981312 4423680 147456 294912 0 8192 0x2090827208421c10790c80724072041c9c10782104c38107041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1131 : run (boxS T true true) 60 4423680 3833856 294912 294912 0 8192 0x41c10790107041e70209082781070138041e4201079e402409e041c20107908041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
