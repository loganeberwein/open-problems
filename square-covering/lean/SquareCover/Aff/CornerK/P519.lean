import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1389 : run (boxS T true true) 60 6635520 4423680 147456 294912 0 8192 0x41c1079030e41c0c3907830e10c381030e7040c39e70c38430e040c39c1030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1390 : run (boxS T true true) 60 6930432 4423680 147456 294912 0 8192 0x41c1079030e41c0c3907830e10c381030e7040c39e70c38430e040c39c1030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
