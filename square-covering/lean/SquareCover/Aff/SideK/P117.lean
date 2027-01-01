import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p355 : run (boxS T true false) 60 8699904 1835008 147456 262144 16384 24576 0x10700e409e0c3830e430e0c39c30e0c390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p356 : run (boxS T true false) 60 8994816 1310720 147456 262144 16384 24576 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p357 : run (boxS T true false) 60 9289728 1310720 147456 262144 16384 24576 0x107041e030e4039c0c39030e79041c10780907030e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
