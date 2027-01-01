import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p403 : run (boxS T true false) 60 6340608 2883584 147456 262144 16384 24576 0x907030e4039e0c3830e430e0c39c30e0c10790c3830e79041c0907830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p404 : run (boxS T true false) 60 6782976 2359296 294912 262144 16384 24576 0x107041e041c09079041c1078107041e7041c10780c3900e7030e40c39e4107041e00e41c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
