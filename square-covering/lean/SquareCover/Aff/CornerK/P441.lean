import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1188 : run (boxS T true true) 60 294912 5013504 294912 294912 0 8192 0x41c10790107041e701070041e401079e4041c010790041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1189 : run (boxS T true true) 60 294912 5603328 294912 294912 0 8192 0x41c10790107041e701078107024039e42041c010790041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1190 : run (boxS T true true) 60 884736 5308416 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
