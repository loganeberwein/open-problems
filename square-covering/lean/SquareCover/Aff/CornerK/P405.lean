import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1105 : run (boxS T true true) 60 2064384 3833856 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1106 : run (boxS T true true) 60 2064384 4423680 294912 294912 0 8192 0x41c1079041c107810c38107041e70430e041c1079e70107041e4107041e0430e041c1079c10c38107041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1107 : run (boxS T true true) 60 2654208 589824 294912 589824 0 8192 0x41c1079030e70107041e409e030e40701e00c39c030e79c0901c078030e700c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
