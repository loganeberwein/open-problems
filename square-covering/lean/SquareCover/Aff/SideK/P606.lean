import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1744 : run (boxS T true true) 60 9068544 4792320 73728 73728 26624 28672 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1745 : run (boxS T true true) 60 9068544 4939776 73728 73728 24576 28672 0x100e7040c39e0430e01c079c10c380701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1746 : run (boxS T true true) 60 8921088 4792320 73728 73728 28672 30720 0x30e01c079041c1078107041e70c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1747 : run (boxS T true true) 60 8921088 4792320 73728 73728 30720 32768 0x30e0c39041c1078107041e70c3830e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
