import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1444 : run (boxS T true true) 60 9216000 4644864 73728 73728 34816 36864 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1445 : run (boxS T true true) 60 9363456 4497408 73728 73728 32768 34816 0x107041e041c107904c1381304e7041c1078107041e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1446 : run (boxS T true true) 60 9363456 4497408 73728 73728 34816 36864 0x107041e041c10790830e7041c1078107041e430e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
