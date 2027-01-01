import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p194 : run (boxS T true false) 60 4644864 3473408 73728 65536 24576 28672 0x107041e041c107904c38130e7041c1381304e421e041c1078107041e4130e04c39c130e04c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p195 : run (boxS T true false) 60 4644864 3604480 73728 65536 24576 26624 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
