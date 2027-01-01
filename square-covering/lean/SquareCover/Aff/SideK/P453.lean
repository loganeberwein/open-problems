import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1315 : run (boxS T true true) 60 8589312 4349952 36864 73728 24576 26624 0x13041e04c13907041e04c1078107041e41c32041c907904c81304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1316 : run (boxS T true true) 60 8663040 4349952 36864 73728 24576 26624 0x1304e04c1390704c1381304e41e04c138107041e41c1304e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1317 : run (boxS T true true) 60 8626176 4349952 73728 73728 26624 28672 0x107041e030e41c0e0c390790c381304e7082409c83204c13908704e413204c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
