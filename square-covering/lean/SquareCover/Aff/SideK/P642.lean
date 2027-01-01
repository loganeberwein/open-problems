import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1844 : run (boxS T true true) 60 8699904 4866048 147456 147456 40960 45056 0x1070824209e041c1079042039c20908327810c3830e704301e0c1079e700724072041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1845 : run (boxS T true true) 60 8699904 4866048 147456 147456 45056 49152 0x107041e041c10279041c107810827082407209e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1846 : run (boxS T true true) 60 8699904 5160960 147456 147456 40960 49152 0x70e01c1079041c1078107041e7041e041c1078107041e41070409e041c1079c10279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
