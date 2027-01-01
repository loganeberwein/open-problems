import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1807 : run (boxS T true true) 60 8552448 5603328 294912 294912 32768 40960 0x107041e041c090c8279040701e01c079c100727830e01c079041c1078107041e7041c807241072041c9e7040c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1808 : run (boxS T true true) 60 8921088 4866048 73728 147456 32768 36864 0x107041e041c1079040701e01c079c101c0780701e780901c0780701e70240701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
