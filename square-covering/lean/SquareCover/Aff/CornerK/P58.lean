import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p161 : run (boxS T true false) 60 3538944 1572864 1179648 524288 24576 32768 0x30e0c3b0c3830ee0c380209c380e70c3830e4320c39ec0c3830e70c3830e4320c39e0c3830e430e0c39c30e0c390c87ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p162 : run (boxS T true false) 60 1179648 1572864 1179648 524288 32768 40960 0x2090827082421e08324c3b0c3830ee0c3830ec30e0c07ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
