import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1161 : run (boxS T true true) 60 1769472 3538944 589824 1179648 24576 32768 0x107041e04c13b041c10781304ee01c381070ec20cbb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1162 : run (boxS T true true) 60 2949120 1179648 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee041c10780c39070241ec107041e0241c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
