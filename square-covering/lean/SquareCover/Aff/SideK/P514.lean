import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1487 : run (boxS T true true) 60 9216000 4644864 73728 73728 40960 43008 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1488 : run (boxS T true true) 60 9216000 4644864 73728 73728 43008 45056 0x701e01c07904c13813041e701c0780701e41304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1489 : run (boxS T true true) 60 9363456 4497408 73728 73728 40960 45056 0x107041e00e41c20c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
