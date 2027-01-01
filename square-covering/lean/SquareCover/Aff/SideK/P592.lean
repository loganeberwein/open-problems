import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1704 : run (boxS T true true) 60 5308416 6488064 589824 589824 24576 32768 0x107041e0240c39c09030e7b041c107809030e70240c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1705 : run (boxS T true true) 60 6193152 5308416 294912 589824 24576 32768 0x41c107908107041e700701e42041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
