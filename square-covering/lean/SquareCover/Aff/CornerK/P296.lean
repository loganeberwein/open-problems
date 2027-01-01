import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p810 : run (boxS T true false) 60 6193152 2621440 294912 524288 24576 32768 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p811 : run (boxS T true false) 60 6782976 2621440 294912 524288 24576 32768 0x30e0c390c3830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p812 : run (boxS T true false) 60 7372800 2621440 294912 524288 24576 32768 0x30e0c390c3830e70c3830e430e0c39e03830e40e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
