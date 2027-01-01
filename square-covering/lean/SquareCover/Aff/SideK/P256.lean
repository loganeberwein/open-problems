import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p741 : run (boxS T true true) 60 4128768 2949120 589824 589824 24576 32768 0x107041e041c107b0241c209078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p742 : run (boxS T true true) 60 3833856 3833856 294912 294912 24576 32768 0x30e04c13900e703804e409c321381304e04c9082704e413204c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p743 : run (boxS T true true) 60 3686400 4276224 147456 147456 24576 32768 0x41e0107901078041e7041c8410721e041c1078102724107041e024209c9c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
