import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1477 : run (boxS T true true) 60 9068544 4497408 73728 73728 40960 45056 0x20c39070c3830e41e0c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1478 : run (boxS T true true) 60 9068544 4644864 73728 73728 40960 43008 0x701e01c079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1479 : run (boxS T true true) 60 9068544 4644864 73728 73728 43008 45056 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1480 : run (boxS T true true) 60 8921088 4497408 73728 73728 45056 49152 0x107041e030e41c0e0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
