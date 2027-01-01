import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1491 : run (boxS T true true) 60 8994816 4571136 147456 147456 0 8192 0x107041e0107041e4041c1079c041c10790107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1492 : run (boxS T true true) 60 9216000 4276224 73728 147456 0 4096 0x701e04041c1079c10107041e7904c138041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1493 : run (boxS T true true) 60 9363456 4276224 73728 147456 0 4096 0x701e04041c1079c10107041e7904c138041c10790107041e70107041e4041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
