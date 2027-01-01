import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1302 : run (boxS T true true) 60 7667712 1769472 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1303 : run (boxS T true true) 60 8552448 589824 294912 589824 24576 32768 0x101c102780701e70430e0c39e04130824e04c139c013904c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1304 : run (boxS T true true) 60 9142272 589824 294912 589824 24576 32768 0x10c380701e704301e01c079e0c3841304e04c139c30e104c1381304e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1305 : run (boxS T true true) 60 8847360 1769472 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
