import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1794 : run (boxS T true true) 60 6488064 5898240 589824 1179648 24576 32768 0x10701e041c107b0c3810701ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1795 : run (boxS T true true) 60 5308416 8257536 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee04c13830ec1304e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1796 : run (boxS T true true) 60 6488064 8257536 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee04c13830ec1304e0c3bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
