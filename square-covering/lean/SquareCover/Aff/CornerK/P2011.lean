import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p5310 : run (boxR T) 60 655360 1441792 131072 131072 417792 425984 0x1087041e041c1079082421c21082780704e70421c1078107041e410870841e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5311 : run (boxR T) 60 917504 1310720 131072 262144 417792 425984 0x13041e0c10790708421c1082780704e4130841e04c1079e041c10827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p5312 : run (boxR T) 60 655360 1835008 131072 262144 417792 425984 0x20390c82703830e40e0c39e0c3830e410701e0c079c30e0c3901c3810701e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
