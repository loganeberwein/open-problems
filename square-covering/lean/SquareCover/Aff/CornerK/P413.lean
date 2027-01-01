import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1124 : run (boxS T true true) 60 3244032 4423680 294912 294912 0 8192 0x41c1079041c107810c38107041e70430e041c1079e70107041e4107041e0430e041c1079c10c38107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1125 : run (boxS T true true) 60 3833856 2949120 294912 589824 0 8192 0x1072041c1079041c8107041e70107041e4041c1079e041c8107041e41072041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
