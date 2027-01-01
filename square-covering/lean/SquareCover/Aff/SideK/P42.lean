import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p130 : run (boxS T true false) 60 4644864 3473408 73728 65536 20480 24576 0x107041e041c107904c832704c3813241e041c13810704e4320c9c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p131 : run (boxS T true false) 60 4644864 3604480 73728 65536 20480 22528 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p132 : run (boxS T true false) 60 4644864 3604480 73728 65536 22528 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
