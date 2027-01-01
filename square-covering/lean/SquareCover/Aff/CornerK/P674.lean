import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1797 : run (boxS T true true) 60 7667712 5898240 589824 1179648 24576 32768 0x1070242039e041c2090827b041c1078107041ee0409c20903827809080e70138324072041c9ec107041e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1798 : run (boxS T true true) 60 8847360 5898240 589824 1179648 24576 32768 0x107041e041c107b041c1078107041ee041c10783210c3830e708430e0c39ec107041e007843041e0c39c10c8327bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
