import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1322 : run (boxS T true true) 60 8626176 4276224 73728 147456 28672 32768 0x130241e04c10790703241e041c1078107041e4039c132041c90327904c3810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1323 : run (boxS T true true) 60 8773632 4276224 73728 147456 28672 32768 0x1304e04c1390704c1381304e41e04c1078107041e41c107041e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
