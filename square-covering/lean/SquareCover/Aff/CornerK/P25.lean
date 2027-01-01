import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p74 : run (boxS T true false) 60 1622016 262144 147456 262144 0 8192 0x701e041c10790430e0c39c10c3830e7830e0c3901c078030e700c39e70c3830e430e00c39c030e79e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p75 : run (boxS T true false) 60 1474560 786432 294912 262144 0 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
