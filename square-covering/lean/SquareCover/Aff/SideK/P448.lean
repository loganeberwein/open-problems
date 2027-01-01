import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1296 : run (boxS T true true) 60 5603328 4128768 294912 589824 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1297 : run (boxS T true true) 60 6488064 2949120 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1298 : run (boxS T true true) 60 6193152 4128768 294912 589824 24576 32768 0x107041e041c107904c138107041e7041c1078107041e413041e041c1079e041c107b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
