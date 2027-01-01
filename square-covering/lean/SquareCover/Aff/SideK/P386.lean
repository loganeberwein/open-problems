import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1110 : run (boxS T true true) 60 8773632 4644864 73728 73728 22528 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1111 : run (boxS T true true) 60 9142272 3833856 294912 294912 16384 24576 0x107041e030e41c0e0c1390790304e7041c03907830e04c139070c381304e41e40e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1112 : run (boxS T true true) 60 8921088 4202496 73728 73728 16384 20480 0x20c139070c381304e41e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
