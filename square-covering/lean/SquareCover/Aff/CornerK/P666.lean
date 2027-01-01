import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1774 : run (boxS T true true) 60 8552448 8552448 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e40907041e0841c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1775 : run (boxS T true true) 60 8552448 9142272 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1776 : run (boxS T true true) 60 9142272 8552448 294912 294912 8192 16384 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
