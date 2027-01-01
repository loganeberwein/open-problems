import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1587 : run (boxS T true true) 60 8626176 4939776 73728 73728 20480 22528 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1588 : run (boxS T true true) 60 8626176 4939776 73728 73728 22528 24576 0x30e01c079041c1078107041e70c107807041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1589 : run (boxS T true true) 60 8773632 4792320 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
