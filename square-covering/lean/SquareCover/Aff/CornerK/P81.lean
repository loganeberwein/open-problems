import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p220 : run (boxS T true false) 60 2064384 3407872 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p221 : run (boxS T true false) 60 1916928 3932160 147456 262144 0 8192 0x30e0c390c3870c3830e430e1e0c381304e41c30e04c139079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p222 : run (boxS T true false) 60 2211840 3932160 147456 262144 0 8192 0x30e0c390870c3830e421e0c381304e41c30e04c13907904c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
