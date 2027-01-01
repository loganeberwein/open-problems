import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p165 : run (boxS T true false) 60 3538944 1572864 1179648 524288 40960 49152 0x20c3b03000e1e1ee00380e78021e00790824320c9c1078082704e70c3830e40c9ec2090c830e70824e020c39c2090827ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p166 : run (boxS T true false) 60 1179648 1572864 1179648 524288 49152 57344 0x82703824209e0824c3b0c8324c830ee0830ec201c07ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
