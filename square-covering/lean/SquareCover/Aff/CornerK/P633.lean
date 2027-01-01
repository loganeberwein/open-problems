import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1696 : run (boxS T true true) 60 7962624 6488064 294912 589824 0 8192 0x204c90872041c107908421c8107041e70107041e4041c1079e08421c8107041e4210872041c1079c041c10790107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1697 : run (boxS T true true) 60 8404992 4866048 147456 147456 0 8192 0x10702409e0107041e4041c1079c041e010724041c9c901078041c901072701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
