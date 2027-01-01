import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1122 : run (boxS T true true) 60 2654208 4423680 294912 294912 0 8192 0x41c1079041c107810c38107041e70430e041c1079e70107041e4107041e0430e041c1079c10c38107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1123 : run (boxS T true true) 60 3244032 3833856 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
