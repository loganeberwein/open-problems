import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p522 : run (boxS T true false) 60 4792320 3604480 73728 65536 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p523 : run (boxS T true false) 60 4792320 3604480 73728 65536 22528 24576 0x107041e041c107904c107813041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p524 : run (boxS T true false) 60 4939776 3473408 73728 65536 20480 24576 0xe0c3900e70c3830e40e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
