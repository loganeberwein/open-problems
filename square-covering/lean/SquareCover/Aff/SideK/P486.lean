import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1405 : run (boxS T true true) 60 7667712 3538944 589824 1179648 32768 40960 0x201079080e700902781027082421e430241e0241c21079e04c20907b030e40c39c0c39030e7830ee082c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1406 : run (boxS T true true) 60 8847360 2949120 589824 589824 32768 40960 0x107041e041c107b0841c381070ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1407 : run (boxS T true true) 60 8552448 3833856 294912 294912 32768 40960 0x107041e041c09079080e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1408 : run (boxS T true true) 60 8404992 4423680 147456 294912 32768 40960 0x1072041c90c81327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
