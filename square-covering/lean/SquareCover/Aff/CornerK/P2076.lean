import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5475 : run (boxR T) 60 393216 1703936 131072 131072 434176 442368 0x3041e0c3901c1078070e7041c20908278107041e41070824209e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5476 : run (boxR T) 60 393216 1966080 131072 131072 434176 442368 0x30e0c390c07830e7041c108783041e410708421e01c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5477 : run (boxR T) 60 655360 1179648 131072 131072 434176 442368 0x304e0139082704c04e0139078201390704c107810701e40139e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
