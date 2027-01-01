import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p223 : run (boxS T true false) 60 2654208 3407872 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p224 : run (boxS T true false) 60 2506752 3932160 147456 262144 0 8192 0x30e0c390870c3830e421e0c381304e41c30e04c13907904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p225 : run (boxS T true false) 60 2801664 3932160 147456 262144 0 8192 0x30e0c39070c3830e41e04c1381304e41c130e04c13907904c138107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
