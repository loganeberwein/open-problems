import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1379 : run (boxS T true true) 60 5160960 4423680 147456 294912 0 8192 0x41c1079040c39c1030e7810c38107041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1380 : run (boxS T true true) 60 5603328 3833856 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1381 : run (boxS T true true) 60 5455872 4423680 147456 294912 0 8192 0x41c1079040c39c1030e7810c38107041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1382 : run (boxS T true true) 60 5750784 4423680 147456 294912 0 8192 0x41c1079040c39c1030e7810c381030e7041e70430e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
