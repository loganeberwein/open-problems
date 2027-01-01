import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p454 : run (boxS T true false) 60 5603328 1572864 294912 524288 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p455 : run (boxS T true false) 60 6193152 1310720 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p456 : run (boxS T true false) 60 6045696 1835008 147456 262144 0 8192 0x30e041c10790c38107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p457 : run (boxS T true false) 60 6340608 1703936 147456 131072 0 8192 0x30e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
