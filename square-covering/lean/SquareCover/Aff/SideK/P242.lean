import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p697 : run (boxS T true true) 60 1474560 4423680 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p698 : run (boxS T true true) 60 2064384 3833856 294912 294912 16384 24576 0x1304e00e4c0c39390704c1380c393024e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p699 : run (boxS T true true) 60 2064384 4423680 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
