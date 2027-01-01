import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1292 : run (boxS T true true) 60 6782976 884736 294912 294912 24576 32768 0x10c3830e70430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1293 : run (boxS T true true) 60 6488064 1769472 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1294 : run (boxS T true true) 60 5308416 2949120 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1295 : run (boxS T true true) 60 5013504 4128768 294912 589824 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e041c0907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
