import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1728 : run (boxS T true true) 60 8773632 4792320 73728 73728 26624 28672 0x701e041c1079041c1078107041e701c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1729 : run (boxS T true true) 60 8773632 4939776 73728 73728 24576 28672 0x10830e70420c39e0430e01c079c10c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1730 : run (boxS T true true) 60 8626176 4866048 73728 147456 28672 32768 0x107041e041c10790c107830e4107041e041c1079c10780701e01c079041c1078107041e7007242041c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
