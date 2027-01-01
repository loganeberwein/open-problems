import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1126 : run (boxS T true true) 60 4423680 2654208 294912 294912 0 8192 0x41c10790107041e70107810708041e4201079e4041e041c20107908041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1127 : run (boxS T true true) 60 4423680 3244032 294912 294912 0 8192 0x41c10790107041e70107810708041e4201079e4041e041c20107908041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1128 : run (boxS T true true) 60 3833856 3833856 294912 294912 0 8192 0x20908272041c1079082409c8107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
