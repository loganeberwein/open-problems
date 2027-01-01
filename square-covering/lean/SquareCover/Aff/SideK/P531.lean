import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1541 : run (boxS T true true) 60 5013504 7667712 294912 589824 16384 24576 0x41c107908107041e70107041e42041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1542 : run (boxS T true true) 60 5603328 7667712 294912 589824 16384 24576 0x41c10790c38107041e70107041e432041c1079e0c38107041e40701e041c1079c30e041c107901c078107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
