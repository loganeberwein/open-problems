import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p780 : run (boxS T true false) 60 7962624 2621440 294912 524288 8192 16384 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c0790c383041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p781 : run (boxS T true false) 60 8404992 2228224 147456 131072 8192 16384 0x320c390c830e702409e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p782 : run (boxS T true false) 60 8404992 2490368 147456 131072 8192 16384 0x320c390c830e7082409e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
