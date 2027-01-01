import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p801 : run (boxS T true false) 60 6782976 2621440 294912 524288 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p802 : run (boxS T true false) 60 7372800 2621440 294912 524288 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p803 : run (boxS T true false) 60 7962624 2621440 294912 524288 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e01c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
