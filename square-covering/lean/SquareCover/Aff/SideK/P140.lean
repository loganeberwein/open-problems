import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p417 : run (boxS T true false) 60 8994816 2359296 147456 262144 16384 24576 0x107030e409e0c3830e430e0c39c30e0c390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p418 : run (boxS T true false) 60 9289728 2359296 147456 262144 16384 24576 0x107041e0c3830e40e0c39c30e0c390c3830e79041c107820c39030e70c3830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
