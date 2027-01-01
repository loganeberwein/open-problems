import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1490 : run (boxS T true true) 60 9363456 4644864 73728 73728 40960 45056 0x301e01c0790c1381304e701c0780701e41304e04c139e01c0780701e41304e041c1079c0701e01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1491 : run (boxS T true true) 60 9216000 4571136 73728 147456 45056 49152 0x30e0c3900e70c0780701e40e0c39e01c0780701e430e04c139c0701e01c0790c1381304e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
