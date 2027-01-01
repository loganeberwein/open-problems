import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p278 : run (boxS T true false) 60 4571136 3932160 147456 262144 16384 24576 0x30e41c0390c078301e7830e0c390380e70380e4301e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p279 : run (boxS T true false) 60 294912 3670016 294912 524288 24576 32768 0xc39c030e780c3830e7030e0c39e70030e700c9e030e0c39c0879e041c10781304e4320c9c2130e04c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
