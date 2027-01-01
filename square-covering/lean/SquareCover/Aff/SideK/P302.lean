import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p867 : run (boxS T true true) 60 3244032 5308416 294912 589824 24576 32768 0xc39030e7030e40c39e0107041e430e041c1079c041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p868 : run (boxS T true true) 60 2949120 6488064 589824 589824 24576 32768 0x1072108421c87041e084c841c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
