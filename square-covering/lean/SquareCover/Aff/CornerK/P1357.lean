import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3631 : run (boxR T) 60 720896 655360 65536 131072 278528 286720 0x2090380e70c3830e4320c9e08240e039c30e0c1390c832790c3830e4320c9c2090827830e0c390c83270841e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3632 : run (boxR T) 60 589824 851968 65536 65536 278528 286720 0x30e0c10790c13832704c381324209e01c107807041e41072041c9c320c908279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
