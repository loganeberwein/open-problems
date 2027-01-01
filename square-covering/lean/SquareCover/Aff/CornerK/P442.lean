import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1191 : run (boxS T true true) 60 294912 6193152 294912 294912 0 8192 0x41c10790107041e7010781070041e401079e4041e041c0107900e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1192 : run (boxS T true true) 60 294912 6782976 294912 294912 0 8192 0x41c10790107041e7010781070041e401079e4041e041c010790041e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1193 : run (boxS T true true) 60 884736 6488064 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
