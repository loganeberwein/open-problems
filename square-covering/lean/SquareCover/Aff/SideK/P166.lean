import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p489 : run (boxS T true false) 60 4792320 3014656 73728 131072 61440 65536 0x1c07810704e7030e0c39e00701e41304e0c39c01c390c3832790c3830e41c2107832090704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p490 : run (boxS T true false) 60 4939776 2949120 73728 65536 61440 65536 0x30e0c390c3830e70c13830e4320c9e0c3830e430e039c30e0c390879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p491 : run (boxS T true false) 60 4939776 3080192 73728 65536 61440 65536 0xc3830e700701e0c1079e030e430e0c39c0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
