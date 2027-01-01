import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1318 : run (boxS T true true) 60 8773632 4202496 73728 73728 24576 28672 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1319 : run (boxS T true true) 60 8736768 4349952 36864 73728 24576 26624 0x30e04c139070c1381304e41e04c1381304e41c1304e04c13907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1320 : run (boxS T true true) 60 8810496 4349952 36864 73728 24576 26624 0x20c39070c381304e41e04c1381304e41c1304e04c13907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1321 : run (boxS T true true) 60 8773632 4349952 73728 73728 26624 28672 0x107041e041c107903830e7041c10780907030e41e430e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
