import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1471 : run (boxS T true true) 60 8773632 4644864 73728 73728 45056 49152 0x701e01c07904c138107041e70072432041c9e01c0780701e4107041e041c1079c1072041c9041c81087279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1472 : run (boxS T true true) 60 9142272 3833856 294912 294912 40960 49152 0x1304e04c1390704c1078107041e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1473 : run (boxS T true true) 60 8994816 4276224 147456 147456 40960 49152 0x304e04c1390704c1381304e41e04c13813041e41c1304e041c1079079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
