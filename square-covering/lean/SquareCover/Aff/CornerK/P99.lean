import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p270 : run (boxS T true false) 60 884736 3932160 294912 262144 16384 24576 0x30e41c0c3907830e0c39070c3830e41e700c3907030e421e0c3830e41c30e0c39079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p271 : run (boxS T true false) 60 1474560 3670016 294912 524288 16384 24576 0xe41c0c390780e09070c38241e700c3907030e41e0c3830e41c30e0c39079e0c3830e430e0c39c1304e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
