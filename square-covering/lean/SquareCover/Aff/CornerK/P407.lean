import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1110 : run (boxS T true true) 60 3244032 1769472 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1111 : run (boxS T true true) 60 3833856 294912 294912 294912 0 8192 0x1072041c10790421c07810070e7040c39e70107041e40701e040c39c1030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1112 : run (boxS T true true) 60 3833856 884736 294912 294912 0 8192 0x1072041c1079041c8107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
