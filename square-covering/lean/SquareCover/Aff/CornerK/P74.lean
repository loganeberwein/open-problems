import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p200 : run (boxS T true false) 60 3538944 2621440 1179648 524288 49152 57344 0x10704e04c390c832704c3830e421e04c13b0c3830e41c30e0c3907830ee0c38241c2107830ec1304e0c0827ba (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p201 : run (boxS T true false) 60 294912 2621440 294912 524288 57344 65536 0x320c930e0c8324c39070c38241e0c3b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p202 : run (boxS T true false) 60 884736 2359296 294912 262144 57344 65536 0x213204c930e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
