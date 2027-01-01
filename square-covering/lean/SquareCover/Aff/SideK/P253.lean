import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p731 : run (boxS T true true) 60 2064384 4128768 294912 589824 24576 32768 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e04c1381304e41c1304e04c13907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p732 : run (boxS T true true) 60 2949120 1179648 589824 1179648 24576 32768 0x20130ec0cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p733 : run (boxS T true true) 60 3833856 589824 294912 589824 24576 32768 0x107041e04c1027810c3830e704320c9e40701e01c079c070e01c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
