import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p407 : run (boxS T true false) 60 8404992 917504 147456 131072 8192 16384 0x320c390c830e708242039e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p408 : run (boxS T true false) 60 8699904 655360 147456 131072 8192 16384 0xe0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p409 : run (boxS T true false) 60 8699904 917504 147456 131072 8192 16384 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
