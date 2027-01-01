import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p159 : run (boxS T true false) 60 3538944 1572864 1179648 524288 16384 24576 0x30e0c3b0c3830ee0c3803801e70380e430e01c39ec0c380e70c3830e430e0c39e0c3830e430e0c39c30e0c393ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p160 : run (boxS T true false) 60 1179648 1572864 1179648 524288 24576 32768 0x320c90830e70824e0c3b0c3830ee0c3830ec30e0c3ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
