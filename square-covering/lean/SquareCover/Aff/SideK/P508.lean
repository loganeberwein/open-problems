import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1467 : run (boxS T true true) 60 8773632 4644864 73728 73728 40960 43008 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1468 : run (boxS T true true) 60 8773632 4644864 73728 73728 43008 45056 0x107041e041c1079041c1078107041e7041c810701e41070e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1469 : run (boxS T true true) 60 8626176 4571136 73728 147456 45056 49152 0x1c90327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1470 : run (boxS T true true) 60 8773632 4497408 73728 73728 45056 49152 0x390703241e0c38304e41c13204c90279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
