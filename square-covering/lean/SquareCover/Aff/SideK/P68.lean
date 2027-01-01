import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p199 : run (boxS T true false) 60 4497408 3604480 73728 65536 30720 32768 0x700e039e041c03908279041c1078107041e703209c0780c390870241e41304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p200 : run (boxS T true false) 60 4644864 3473408 73728 65536 28672 32768 0x107041e041c107904c1381304e7041c107810704e4320c9e041c1078107041e41304e04c139c10704e041c1390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
