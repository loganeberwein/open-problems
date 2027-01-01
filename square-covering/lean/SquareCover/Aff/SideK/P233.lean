import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p668 : run (boxS T true false) 60 5455872 3407872 147456 262144 40960 49152 0x30e0c39c0c078301e790c3830e430e0c39c304e0c390c3830e7830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p669 : run (boxS T true false) 60 5750784 3407872 147456 262144 40960 49152 0x30e0c39c0c3830e790c3830e430e039c30e0c390c3830e7830e0390870c3830e430e039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p670 : run (boxS T true false) 60 5603328 3932160 294912 262144 40960 49152 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
