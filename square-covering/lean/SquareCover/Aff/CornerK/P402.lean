import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1096 : run (boxS T true true) 60 294912 3833856 294912 294912 0 8192 0x41c10790107041e702090781070804e409e4041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1097 : run (boxS T true true) 60 147456 4423680 147456 294912 0 8192 0x41c010790041e7901c080e7810c38107041e70041e4301e041c039080e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1098 : run (boxS T true true) 60 442368 4423680 147456 294912 0 8192 0x41c107901c07810c38107041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1099 : run (boxS T true true) 60 884736 3833856 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
