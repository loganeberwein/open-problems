import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1504 : run (boxS T true true) 60 8699904 4571136 147456 147456 53248 57344 0x3204c90704e0c8324209c139041c8090727041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1505 : run (boxS T true true) 60 9142272 3833856 294912 294912 49152 57344 0x1304e04c1390704c1381304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1506 : run (boxS T true true) 60 8994816 4276224 147456 147456 49152 57344 0x90703830e41e0c3830e41c30e0c139079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1507 : run (boxS T true true) 60 8921088 4571136 73728 147456 49152 53248 0x30e01c0790270c0780701e420c39e01c0780701e430e0c39c0701e01c0790c38304e79041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
