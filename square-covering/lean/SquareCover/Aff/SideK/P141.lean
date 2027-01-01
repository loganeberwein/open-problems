import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p419 : run (boxS T true false) 60 8994816 2752512 147456 131072 16384 24576 0xc3900e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p420 : run (boxS T true false) 60 8994816 3014656 147456 131072 16384 24576 0xc39030e70830e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p421 : run (boxS T true false) 60 9289728 2883584 147456 262144 16384 24576 0x907030e4039e0c3830e430e0c39c30e0c390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
