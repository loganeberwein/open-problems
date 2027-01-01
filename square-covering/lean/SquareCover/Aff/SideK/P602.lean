import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1731 : run (boxS T true true) 60 8773632 4792320 73728 73728 28672 30720 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1732 : run (boxS T true true) 60 8773632 4792320 73728 73728 30720 32768 0x30e0c39041c1078107041e70c3830e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1733 : run (boxS T true true) 60 8773632 4939776 73728 73728 28672 32768 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1734 : run (boxS T true true) 60 8699904 5160960 147456 147456 24576 28672 0x107041e041c1079041c1078107041e7041c10781070824209e410702409e041c20908279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
