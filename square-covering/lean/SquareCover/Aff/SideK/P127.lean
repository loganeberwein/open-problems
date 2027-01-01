import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p383 : run (boxS T true false) 60 6193152 1572864 294912 524288 57344 65536 0x30e0c390c3830e704c107813041e430e0c39e03209c3830e40701e1c20901c0787b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p384 : run (boxS T true false) 60 6782976 1310720 294912 262144 57344 65536 0x101c0c3807009e7803021e0c079e700878301e40e03904c83270c83241e03824320c9c32139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p385 : run (boxS T true false) 60 6782976 1835008 294912 262144 57344 65536 0x30e0c390380e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
