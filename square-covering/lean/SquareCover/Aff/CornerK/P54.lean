import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p152 : run (boxS T true false) 60 3244032 1835008 294912 262144 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p153 : run (boxS T true false) 60 3833856 1572864 294912 524288 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
