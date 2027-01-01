import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1108 : run (boxS T true true) 60 3244032 589824 294912 589824 0 8192 0x41c10790107041e70107041e4041c39e0107041e40701e040c39c1030e79c041c3901c0781030e700c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1109 : run (boxS T true true) 60 2654208 1769472 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
