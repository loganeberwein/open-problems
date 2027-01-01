import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p574 : run (boxS T true false) 60 8404992 1966080 147456 131072 8192 16384 0x320c390c830e702409e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p575 : run (boxS T true false) 60 8699904 1703936 147456 131072 8192 16384 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p576 : run (boxS T true false) 60 8699904 1966080 147456 131072 8192 16384 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
