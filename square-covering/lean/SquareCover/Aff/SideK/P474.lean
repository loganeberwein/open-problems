import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1371 : run (boxS T true true) 60 9216000 4276224 73728 147456 24576 28672 0x1304e041c10790704c138107041e41e041c1078107041e40c39c107041e041c1079030e7904c13813041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1372 : run (boxS T true true) 60 9363456 4276224 73728 147456 24576 28672 0x1304e04c1390704c1381304e41e041c1078107041e41c107041e041c1079027904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
