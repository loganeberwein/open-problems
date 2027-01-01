import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1386 : run (boxS T true true) 60 6045696 4423680 147456 294912 0 8192 0x41c1079030e40c39c0c9030e7810c381030e7040c39e70430e040c39c1030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1387 : run (boxS T true true) 60 6340608 4423680 147456 294912 0 8192 0x41c1079030e41c0c39030e7830e10c381030e7040c39e70c8430e040c39c1030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1388 : run (boxS T true true) 60 6782976 3833856 294912 294912 0 8192 0x41c10790107041e70107041e4041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
