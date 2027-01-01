import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p211 : run (boxS T true false) 60 442368 3801088 147456 131072 0 8192 0xe0390c3830e70c3830e430e0c39e0430e01c1079c304e01c10790c3813279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p212 : run (boxS T true false) 60 442368 4063232 147456 131072 0 8192 0x30e0c390c3870c3830e430e039e0c381304e41c30e04c13903879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p213 : run (boxS T true false) 60 737280 3407872 147456 262144 0 8192 0x3830e70c3830e4320c39e0430e039c30e0c390c3830e790830e4209c213830e0c39070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
