import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p257 : run (boxS T true false) 60 1916928 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p258 : run (boxS T true false) 60 2211840 3932160 147456 262144 8192 16384 0x3830e7030e0c39e030e0c39c0c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p259 : run (boxS T true false) 60 2654208 3407872 294912 262144 8192 16384 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
