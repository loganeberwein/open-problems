import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1031 : run (boxS T true false) 60 6193152 3932160 294912 262144 8192 16384 0xc387030e1e01c0790c38107041e7030e1c0c38780701e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1032 : run (boxS T true false) 60 6782976 3407872 294912 262144 8192 16384 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1033 : run (boxS T true false) 60 6782976 3932160 294912 262144 8192 16384 0xc38327030e09e01c0790c38107041e7030e09c0c38780701e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
