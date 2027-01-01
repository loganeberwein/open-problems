import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1089 : run (boxS T true true) 60 884736 1769472 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1090 : run (boxS T true true) 60 1474560 589824 294912 589824 0 8192 0x41c10790270107041e409e040701e00c39c030e79c101c078030e700c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1091 : run (boxS T true true) 60 2064384 589824 294912 589824 0 8192 0x41c10790270107041e409e040701e00c39c030e79c101c078030e700c39e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
