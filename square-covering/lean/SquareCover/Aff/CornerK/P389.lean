import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1066 : run (boxS T true false) 60 6193152 3670016 294912 524288 24576 32768 0x1c3830e7030e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1067 : run (boxS T true false) 60 6782976 3670016 294912 524288 24576 32768 0x1c07830e700701e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
