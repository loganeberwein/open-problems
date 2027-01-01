import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1481 : run (boxS T true true) 60 8921088 4644864 73728 73728 45056 47104 0x701e01c07904c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1482 : run (boxS T true true) 60 8921088 4644864 73728 73728 47104 49152 0x701e01c07904c1381304e701c0780701e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1483 : run (boxS T true true) 60 9068544 4497408 73728 73728 45056 49152 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
