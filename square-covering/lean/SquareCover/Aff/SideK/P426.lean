import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1233 : run (boxS T true true) 60 9179136 4349952 36864 73728 22528 24576 0xe04c139070c381304e41e04c1381304e41c1304e04c13907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1234 : run (boxS T true true) 60 9252864 4349952 36864 73728 22528 24576 0xc3907030e41e04c1381304e41c1304e04c13907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1235 : run (boxS T true true) 60 9363456 4202496 73728 73728 20480 24576 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
