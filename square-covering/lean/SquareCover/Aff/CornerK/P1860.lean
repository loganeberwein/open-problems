import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4913 : run (boxR T) 60 2031616 720896 65536 65536 376832 385024 0x4e04c10790827041c02781070209e4304e04c1079e04c107810701e420139c072021c904c210781070841e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4914 : run (boxR T) 60 1900544 917504 65536 131072 376832 385024 0x701e04c1390c38270c38130e4301e09e0c82421c20907908430e09c30e0390c827810708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
