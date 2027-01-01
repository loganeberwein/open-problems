import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p653 : run (boxS T true false) 60 5750784 3407872 147456 262144 32768 40960 0x3827030e0c39e0c3830e42039c30e0c1390c3830e790841c30e0908781070380e409e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p654 : run (boxS T true false) 60 5603328 3932160 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p655 : run (boxS T true false) 60 6193152 3670016 294912 524288 32768 40960 0x1c078107041e4107041e041c1079c0701e041c09079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p656 : run (boxS T true false) 60 6782976 3670016 294912 524288 32768 40960 0x1c078107041e4107041e041c1079c0701e041c1079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
