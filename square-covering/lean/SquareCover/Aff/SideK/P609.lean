import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1755 : run (boxS T true true) 60 9216000 4939776 73728 73728 24576 28672 0x10270409e0430e01c079c10c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1756 : run (boxS T true true) 60 9363456 4792320 73728 73728 24576 26624 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1757 : run (boxS T true true) 60 9363456 4792320 73728 73728 26624 28672 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1758 : run (boxS T true true) 60 9363456 4939776 73728 73728 24576 28672 0x1070409e0430e01c079c10c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
