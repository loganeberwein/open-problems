import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p518 : run (boxS T true false) 60 4939776 3473408 73728 65536 16384 20480 0x30e0c390c3830e70c38107041e430e0c1079e04c1078107041e43041e041c1079c107041e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p519 : run (boxS T true false) 60 4939776 3604480 73728 65536 16384 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
