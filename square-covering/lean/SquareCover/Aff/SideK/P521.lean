import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1511 : run (boxS T true true) 60 9289728 4571136 147456 147456 49152 53248 0x107030e41e0c3830e41c30e0c3907904c13813041e703830e41c30e0c3907830e0c39070c3830e41e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1512 : run (boxS T true true) 60 9289728 4571136 147456 147456 53248 57344 0x107041e041c10790c381304e7041c10781070241e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
