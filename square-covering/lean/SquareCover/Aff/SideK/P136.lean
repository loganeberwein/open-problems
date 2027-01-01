import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p405 : run (boxS T true false) 60 6635520 2883584 147456 262144 16384 24576 0x107041e0830e40c39c30e0c390c3830e79041c10780c39030e703830e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p406 : run (boxS T true false) 60 6930432 2883584 147456 262144 16384 24576 0x107041e030e4039c0c39030e79041c10780907030e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p407 : run (boxS T true false) 60 7372800 2359296 294912 262144 16384 24576 0x107041e041c107904c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
