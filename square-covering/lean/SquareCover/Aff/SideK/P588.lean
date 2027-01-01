import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1695 : run (boxS T true true) 60 9142272 7372800 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1696 : run (boxS T true true) 60 9142272 7962624 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1697 : run (boxS T true true) 60 8404992 8552448 147456 294912 16384 24576 0x107041e010724041c9c107904c381320830e4c90704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
