import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1028 : run (boxS T true false) 60 5603328 3407872 294912 262144 8192 16384 0x30e041c10790c38107041e70c38107041e4302039e041c10380e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1029 : run (boxS T true false) 60 5603328 3932160 294912 262144 8192 16384 0xc387030e1e01c0790c38107041e7030e1c0c38780701e4304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1030 : run (boxS T true false) 60 6193152 3407872 294912 262144 8192 16384 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
