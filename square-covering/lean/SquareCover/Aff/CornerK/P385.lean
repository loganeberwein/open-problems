import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1055 : run (boxS T true false) 60 6193152 3670016 294912 524288 16384 24576 0x4c13830e701304e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1056 : run (boxS T true false) 60 6782976 3670016 294912 524288 16384 24576 0x4c13830e701304e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1057 : run (boxS T true false) 60 7372800 3670016 294912 524288 16384 24576 0x4c138130e701304e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
