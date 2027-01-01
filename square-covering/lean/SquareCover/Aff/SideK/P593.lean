import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1706 : run (boxS T true true) 60 6782976 5308416 294912 589824 24576 32768 0x41c107908107041e70107041e42041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1707 : run (boxS T true true) 60 6488064 6488064 589824 589824 24576 32768 0x107041e0240c39c09030e7b041c107809030e70240c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1708 : run (boxS T true true) 60 5308416 7667712 589824 589824 24576 32768 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
