import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p148 : run (boxS T true false) 60 589824 1572864 589824 524288 0 8192 0x107041e040c39c1030e7b041c10781030e7040c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p149 : run (boxS T true false) 60 1769472 1572864 589824 524288 0 8192 0x30e041c10790c8130e70c813241e040c39c1030e7b041c10781030e7040c39ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
