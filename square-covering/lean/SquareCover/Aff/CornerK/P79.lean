import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p214 : run (boxS T true false) 60 1032192 3407872 147456 262144 0 8192 0x30e041c10790209c20390827810380e70380e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p215 : run (boxS T true false) 60 737280 3932160 147456 262144 0 8192 0x30e0c390c3870c3830e430e1e0c381304e41c30e04c139079041c103878107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p216 : run (boxS T true false) 60 1032192 3932160 147456 262144 0 8192 0x30e0c390c3870c3830e430e1e0c381304e41c30e04c139079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
