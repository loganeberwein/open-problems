import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p156 : run (boxS T true false) 60 2949120 1572864 589824 524288 8192 16384 0x107041e0401e0079c0e0079041c107810270409e7b040e039c0e0390c3830e7830e01c13901c3810704e70c383241ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p157 : run (boxS T true false) 60 4128768 1572864 589824 524288 8192 16384 0x107041e041c107b041c1078107041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p158 : run (boxS T true false) 60 1179648 1572864 1179648 524288 16384 24576 0x320c390c3830e7038324e0c3b0c3830ee0c3830ec30e0c3ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
