import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1508 : run (boxS T true true) 60 9068544 4571136 73728 147456 49152 53248 0x30e0c39070c3830e41e0c0780701e409c0701e01c0790830e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1509 : run (boxS T true true) 60 8994816 4571136 147456 147456 53248 57344 0x107041e030e41c30e0c3907904c13813041e700e41c0e0c3907830e0c39070c3830e41e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1510 : run (boxS T true true) 60 9289728 4276224 147456 147456 49152 57344 0x107041e0241c20c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
