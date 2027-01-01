import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p217 : run (boxS T true false) 60 1474560 3407872 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p218 : run (boxS T true false) 60 1327104 3932160 147456 262144 0 8192 0x30e0c390c3870c3830e430e1e0c381304e41c30e04c139079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p219 : run (boxS T true false) 60 1622016 3932160 147456 262144 0 8192 0x30e0c390c3870c3830e430e1e0c381304e41c30e04c139079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
