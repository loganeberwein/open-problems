import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1302 : run (boxS T true true) 60 589824 8847360 589824 589824 16384 24576 0x107041e041c107b041c041e0107901078041e7810701078041e4041e01079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1303 : run (boxS T true true) 60 1769472 8257536 589824 1179648 16384 24576 0x107041e0409c1027b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1304 : run (boxS T true true) 60 2949120 5898240 589824 1179648 16384 24576 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
