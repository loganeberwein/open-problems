import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1557 : run (boxS T true true) 60 6930432 9142272 147456 294912 16384 24576 0x107041e041c1079041c107801c390107041e7030e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1558 : run (boxS T true true) 60 7372800 5013504 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1559 : run (boxS T true true) 60 7372800 5603328 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
