import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1373 : run (boxS T true true) 60 9289728 4276224 147456 147456 28672 32768 0x1070241e0c381304e41c30e04c1390790c1381304e7030e41c20c39078304e04c1390704c1381304e41e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1374 : run (boxS T true true) 60 9179136 4497408 36864 73728 24576 26624 0x107041e041c10790430e0c39c10c3830e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
