import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p676 : run (boxS T true false) 60 4866048 3276800 147456 131072 53248 57344 0x30e039c0c3830e780e090870c3830e40e09e700c3830e70304e0c39e0c3830e430e0c39c30e0c390c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p677 : run (boxS T true false) 60 4866048 3538944 147456 131072 49152 57344 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p678 : run (boxS T true false) 60 5160960 3407872 147456 262144 49152 57344 0x701e041c1079c01c0878107041e7801c079041c1078107041e700701e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p679 : run (boxS T true false) 60 5013504 3932160 294912 262144 49152 57344 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
