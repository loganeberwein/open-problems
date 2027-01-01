import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1147 : run (boxS T true true) 60 589824 1179648 589824 1179648 16384 24576 0x1070e041c07b04c0902783041ee041c10781030e7040c9ec3041e0409c107bb (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1148 : run (boxS T true true) 60 1769472 1179648 589824 1179648 16384 24576 0x107041e041c107b041c1078107041ee041c107830e10c830e70420c39ec107041e040c39c1030e7bb (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
