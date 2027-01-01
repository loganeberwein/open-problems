import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1052 : run (boxS T true false) 60 5013504 3407872 294912 262144 16384 24576 0x7041e0c1082790409c0907820908270824209e7024c10380e7820908270240e039e40908270c38324e0824209c320c939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1053 : run (boxS T true false) 60 5013504 3932160 294912 262144 16384 24576 0x4c13830e7010700e409e04209c0e03908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1054 : run (boxS T true false) 60 5603328 3670016 294912 524288 16384 24576 0x4c13830e701304e0c39e0c3830e430e0c39c30e0c390c10783009e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
