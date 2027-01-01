import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p986 : run (boxS T true true) 60 9142272 884736 294912 294912 16384 24576 0x41c107901c078107041e7010701e40701e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p987 : run (boxS T true true) 60 8847360 1769472 589824 589824 16384 24576 0x90700e4039e040c39c09030e7b0107041e404c1079c041c901072780c10790304e7010724041c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p988 : run (boxS T true true) 60 7667712 2949120 589824 589824 16384 24576 0x9027041e02409c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p989 : run (boxS T true true) 60 7372800 3833856 294912 294912 16384 24576 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
