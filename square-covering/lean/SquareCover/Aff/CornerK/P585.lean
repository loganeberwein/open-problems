import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1570 : run (boxS T true true) 60 8552448 3833856 294912 294912 16384 24576 0x1304e04c139070c8132409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1571 : run (boxS T true true) 60 8552448 4423680 294912 294912 16384 24576 0x107041e041c10790c3830e41c30e0c3907830e0c39070c3830e41e7041c381070e4320c90704e0c83241c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1572 : run (boxS T true true) 60 9142272 3833856 294912 294912 16384 24576 0x1304e04c1390704c1381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1573 : run (boxS T true true) 60 8994816 4423680 147456 294912 16384 24576 0x107041e041c10790c3830e41c30e0c3907830e0c39070c3830e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
