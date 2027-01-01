import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1648 : run (boxS T true true) 60 9289728 4423680 147456 294912 49152 57344 0x107004e41e013830e41c130e0c39079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1649 : run (boxS T true true) 60 5308416 1179648 589824 1179648 57344 65536 0x10701e041c107b0c3810701ee041c1078107041ec107041e041c1087bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1650 : run (boxS T true true) 60 6488064 1179648 589824 1179648 57344 65536 0x107041e041c107b041c1078107041ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
