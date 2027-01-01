import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1063 : run (boxS T true false) 60 5013504 3407872 294912 262144 24576 32768 0x107041e0c07904c1078301e7041c10380e7813040e039e4108270c3830e4321e04209c30e0c3939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1064 : run (boxS T true false) 60 5013504 3932160 294912 262144 24576 32768 0x1c07830e70027009e0209c0830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1065 : run (boxS T true false) 60 5603328 3670016 294912 524288 24576 32768 0xc3830e70301e0c39e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
