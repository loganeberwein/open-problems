import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p609 : run (boxS T true false) 60 4792320 3604480 73728 65536 24576 26624 0x107041e041c10790c138304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p610 : run (boxS T true false) 60 4792320 3604480 73728 65536 26624 28672 0x13041e041c10790c138304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
