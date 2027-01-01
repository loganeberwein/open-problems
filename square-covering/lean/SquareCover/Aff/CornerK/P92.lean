import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p250 : run (boxS T true false) 60 884736 3407872 294912 262144 8192 16384 0x301e0c07904c1078070409e7041c1078209027082409e410704e0241c0939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p251 : run (boxS T true false) 60 737280 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e790841c30e107810704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p252 : run (boxS T true false) 60 1032192 3932160 147456 262144 8192 16384 0xc3830e7030e0c39e030e0c39c0c3830e79041c21078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
