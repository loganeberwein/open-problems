import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p68 : run (boxS T true false) 60 442368 262144 147456 262144 0 8192 0x701e041c10790430e0c39c10c3830e7830e0c390c38030e700c39e70c3830e430e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p69 : run (boxS T true false) 60 294912 786432 294912 262144 0 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p70 : run (boxS T true false) 60 737280 262144 147456 262144 0 8192 0x701e041c10790430e0c39c10c3830e7830e0c390c38030e700c39e70c3830e430e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
