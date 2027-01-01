import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p572 : run (boxS T true false) 60 5750784 3801088 147456 131072 20480 24576 0x1c079041c1078107041e700701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p573 : run (boxS T true false) 60 5750784 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p574 : run (boxS T true false) 60 6045696 3276800 147456 131072 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c138107041e430e041c1079c107041e041c107904c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p575 : run (boxS T true false) 60 6045696 3538944 147456 131072 16384 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
