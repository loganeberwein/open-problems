import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5360 : run (boxR T) 60 1507328 720896 65536 65536 425984 434176 0x4e04c10790827041c07810701e4304e04c1079e04c1078107041e40e0c139c072021c904c10781070841e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5361 : run (boxR T) 60 1441792 917504 131072 131072 425984 434176 0x320c39082410701e041c079c108278101c807270421e70824070e01c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5362 : run (boxR T) 60 1638400 65536 65536 65536 425984 430080 0x107041e04c1390c3827041c10781304e430e09e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
