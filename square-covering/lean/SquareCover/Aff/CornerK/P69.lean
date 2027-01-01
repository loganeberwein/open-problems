import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p187 : run (boxS T true false) 60 1769472 2621440 589824 524288 16384 24576 0x107040e1e020c39c30e0c390c3830e7b0380e430e0c39c30e0c390c3830e7830e0c390c83270c8324ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p188 : run (boxS T true false) 60 3538944 2621440 1179648 524288 16384 24576 0x10704e0c3b04c13830ee04c13830ec13041e0c3ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p189 : run (boxS T true false) 60 589824 2621440 589824 524288 24576 32768 0x30e0c390c83270c8324e0c3b04c3830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
