import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1584 : run (boxS T true true) 60 8773632 4939776 73728 73728 18432 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1585 : run (boxS T true true) 60 8626176 4792320 73728 73728 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1586 : run (boxS T true true) 60 8626176 4792320 73728 73728 22528 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c090279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
