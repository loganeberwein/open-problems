import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1754 : run (boxS T true true) 60 6488064 5898240 589824 1179648 8192 16384 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1755 : run (boxS T true true) 60 5308416 8257536 589824 1179648 8192 16384 0x107041e0241304e0c39c0904c13830e7b041c10780904c13830e70241304e0c39ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1756 : run (boxS T true true) 60 6488064 7667712 589824 589824 8192 16384 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
