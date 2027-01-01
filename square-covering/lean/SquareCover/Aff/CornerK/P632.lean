import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1694 : run (boxS T true true) 60 7962624 5308416 294912 589824 0 8192 0x210872041c107908421c8107041e70107041e4041c1079e08421c8107041e4210872040c9c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1695 : run (boxS T true true) 60 7372800 6488064 294912 589824 0 8192 0x41c10790107041e70107041e4041c1079e0107041e4041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
