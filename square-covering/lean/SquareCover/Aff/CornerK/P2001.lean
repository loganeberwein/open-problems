import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5284 : run (boxR T) 60 1507328 720896 65536 65536 417792 425984 0x907009e01c904c107813041e70824090701e01c9e021c8241070841e0241c0279c21021c8279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5285 : run (boxR T) 60 1441792 917504 131072 131072 417792 425984 0x30e0c3904209c07810701e7082430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5286 : run (boxR T) 60 1638400 131072 65536 131072 417792 425984 0x30e01c07904c13830e70c380701e41304e0c39e0c382421c30e0908790841c210781304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
