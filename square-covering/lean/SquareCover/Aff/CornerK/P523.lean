import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1399 : run (boxS T true true) 60 7962624 2064384 294912 294912 0 8192 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1400 : run (boxS T true true) 60 8404992 147456 147456 147456 0 8192 0x30e0c390c3830e70c832430e04c39e0107041e430e041c1079c2010724041c9c90409c38041c9081072701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
