import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p628 : run (boxS T true false) 60 5455872 3538944 147456 131072 28672 32768 0x107041e041c107904c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p629 : run (boxS T true false) 60 5750784 3276800 147456 131072 24576 32768 0x2039070c3830e40e039e0c3830e40e0c39c30e0c1390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
