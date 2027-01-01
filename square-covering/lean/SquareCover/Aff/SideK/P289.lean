import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p836 : run (boxS T true true) 60 3244032 7667712 294912 589824 16384 24576 0x41c10790107041e70107041e4041c1079e0107041e42041c1079c041c107908107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p837 : run (boxS T true true) 60 2654208 8847360 294912 589824 16384 24576 0x1c390107041e7030e4041c1079e0107041e432041c1079c041c107908107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
