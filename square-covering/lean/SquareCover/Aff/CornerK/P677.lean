import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1804 : run (boxS T true true) 60 5308416 8257536 589824 1179648 32768 40960 0x107041e0c3841c30e107b041c107830e1070c3841ee04c138c1304e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1805 : run (boxS T true true) 60 6488064 8257536 589824 1179648 32768 40960 0x107041e0c3841c30e107b041c107830e1070c3841ee04c138c1304e3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1806 : run (boxS T true true) 60 7667712 5898240 589824 1179648 32768 40960 0x107041e041c107b024209c382090872e041c102781027080e420c39ec210870e041c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
