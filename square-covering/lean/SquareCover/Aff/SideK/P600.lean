import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1725 : run (boxS T true true) 60 8626176 4792320 73728 73728 26624 28672 0x107041e041c1079041c1078107041e7041c8107241072041c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1726 : run (boxS T true true) 60 8626176 4939776 73728 73728 24576 28672 0x10830e701c82410720c9e040701e01c079c20901c807279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1727 : run (boxS T true true) 60 8773632 4792320 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
