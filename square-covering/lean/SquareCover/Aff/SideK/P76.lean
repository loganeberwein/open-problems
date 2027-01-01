import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p222 : run (boxS T true false) 60 4644864 3473408 73728 65536 32768 34816 0x107041e041c107904c10781304e7041c1078107041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p223 : run (boxS T true false) 60 4644864 3473408 73728 65536 34816 36864 0x107041e041c107904c107813041e7041c1078107041e41304e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p224 : run (boxS T true false) 60 4644864 3604480 73728 65536 32768 36864 0x1c0780701e700701e01c079e00701e4107041e041c1079c01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
