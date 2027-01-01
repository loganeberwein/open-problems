import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1159 : run (boxS T true true) 60 1179648 1179648 1179648 1179648 24576 32768 0x107041e041c107b0c381070ee041c1078107041ec107041e041c107bb032c107041e0c107b832041c107b01078107041eee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1160 : run (boxS T true true) 60 589824 3538944 589824 1179648 24576 32768 0x107041e04c13b041c1007801e7810701078041e4209ee08c107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
