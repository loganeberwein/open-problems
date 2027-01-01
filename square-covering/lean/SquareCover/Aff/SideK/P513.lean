import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1484 : run (boxS T true true) 60 9068544 4644864 73728 73728 45056 49152 0x701e01c0790c3830e701c0780701e430e04c139e01c0780701e41304e04c139c0701e01c07904c13813041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1485 : run (boxS T true true) 60 9289728 4276224 147456 147456 40960 49152 0x30e0c39070c38304e41e04c1381304e41c1304e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1486 : run (boxS T true true) 60 9216000 4497408 73728 73728 40960 45056 0x10700e41e0c3830e41c30e04c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
