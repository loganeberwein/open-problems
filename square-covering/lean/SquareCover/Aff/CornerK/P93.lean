import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p253 : run (boxS T true false) 60 1474560 3407872 294912 262144 8192 16384 0x30e0c390c3830e70c3830e4301e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p254 : run (boxS T true false) 60 1327104 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p255 : run (boxS T true false) 60 1622016 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p256 : run (boxS T true false) 60 2064384 3407872 294912 262144 8192 16384 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
