import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p634 : run (boxS T true false) 60 6782976 3670016 294912 524288 24576 32768 0x1c0780701e700701e01c079e041c1078107041e4107041e041c1079c107041e041c1079041c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p635 : run (boxS T true false) 60 7372800 3670016 294912 524288 24576 32768 0x1c0780701e700701e01c079e04c1078107041e430e041c1079c107041e041c107904c1078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
