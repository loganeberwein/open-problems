import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1149 : run (boxS T true true) 60 589824 3538944 589824 1179648 16384 24576 0x107041e024c107b041c1007801e7810701078041e4209ee0c3830ec10702409e041c09027bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1150 : run (boxS T true true) 60 1769472 3538944 589824 1179648 16384 24576 0x107041e0830e41c0c3907b041c10780c3907030e4ee041c1078107041ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
