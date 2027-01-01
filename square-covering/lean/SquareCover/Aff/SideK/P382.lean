import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1098 : run (boxS T true true) 60 8626176 4644864 73728 73728 22528 24576 0x107041e041c1079041c1078107041e7041c10781070824209e410702409e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1099 : run (boxS T true true) 60 8736768 4460544 36864 36864 20480 21504 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1100 : run (boxS T true true) 60 8736768 4460544 36864 36864 21504 22528 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
