import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1239 : run (boxS T true true) 60 2654208 7667712 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1240 : run (boxS T true true) 60 3244032 7667712 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
