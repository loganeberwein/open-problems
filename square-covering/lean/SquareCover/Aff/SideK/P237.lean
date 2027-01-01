import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p680 : run (boxS T true false) 60 5455872 3407872 147456 262144 49152 57344 0x301e0c139c01c078107041e780c390c3830e700701e413041e0c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p681 : run (boxS T true false) 60 5750784 3407872 147456 262144 49152 57344 0x30e0c39c0c3830e780c390c3830e7030e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p682 : run (boxS T true false) 60 5603328 3932160 294912 262144 49152 57344 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p683 : run (boxS T true false) 60 6488064 3670016 589824 524288 49152 57344 0x701e041c1079c01c078107041e7b001c078107041e7003827030e0c39e00e421c0c390c380e79ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
