import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p602 : run (boxS T true false) 60 8994816 3801088 147456 131072 16384 20480 0x30e0c3830e41c30e0c390790c3813041e70c3830e0c39070c3830e41e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p603 : run (boxS T true false) 60 8994816 3801088 147456 131072 20480 24576 0x30e1c0c38790c3830e700c387030e1e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p604 : run (boxS T true false) 60 8994816 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
