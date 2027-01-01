import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p268 : run (boxS T true false) 60 294912 3670016 294912 524288 16384 24576 0x30e421c0c390827830e0c39070c3830e41e700c39087030e41e0c3830e41c30e0c939e04c13810704e4321c30e0c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p269 : run (boxS T true false) 60 884736 3407872 294912 262144 16384 24576 0x1304e0c1390c3830e704c13813041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
