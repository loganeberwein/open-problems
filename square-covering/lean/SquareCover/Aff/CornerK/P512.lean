import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1368 : run (boxS T true true) 60 5603328 1769472 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1369 : run (boxS T true true) 60 6193152 294912 294912 294912 0 8192 0x41c1079040c39c1030e7810c3830e70430e0c39e70107041e41030e7040c39e0430e0c39c10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1370 : run (boxS T true true) 60 6193152 884736 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
