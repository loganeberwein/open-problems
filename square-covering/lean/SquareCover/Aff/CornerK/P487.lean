import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1299 : run (boxS T true true) 60 589824 6488064 589824 589824 16384 24576 0x107041e041c107b041c041e0107901078041e7810701078041e4041e01079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1300 : run (boxS T true true) 60 1769472 5898240 589824 1179648 16384 24576 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1301 : run (boxS T true true) 60 589824 7667712 589824 589824 16384 24576 0x1070241e041c107b0241c041e0107901078041e7810701078041e4041e01079ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
