import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1416 : run (boxS T true true) 60 8773632 4644864 73728 73728 34816 36864 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1417 : run (boxS T true true) 60 8626176 4571136 73728 147456 36864 40960 0xc908107272041c81072410720409c9c390c8107240c9c81072024209c904c81072704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1418 : run (boxS T true true) 60 8773632 4497408 73728 73728 36864 38912 0x107041e041c107904c1381304e7041c1078107041e41304e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
