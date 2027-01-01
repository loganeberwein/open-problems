import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1474 : run (boxS T true true) 60 8921088 4497408 73728 73728 40960 45056 0x30e04c139070c1381304e41e04c1381304e41c1304e041c1079079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1475 : run (boxS T true true) 60 8921088 4644864 73728 73728 40960 43008 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1476 : run (boxS T true true) 60 8921088 4644864 73728 73728 43008 45056 0x701e01c079041c1078107041e701c07807041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
