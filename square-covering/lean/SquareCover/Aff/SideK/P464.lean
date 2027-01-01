import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1343 : run (boxS T true true) 60 9142272 3833856 294912 294912 24576 32768 0x107041e041c107907041c1078107041e409e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1344 : run (boxS T true true) 60 8921088 4202496 73728 73728 24576 28672 0x13041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1345 : run (boxS T true true) 60 8921088 4349952 73728 73728 24576 26624 0x107041e0c381304e41c30e04c1390790c381304e700e41c0c39078304e04c1390704c1381304e41e41304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1346 : run (boxS T true true) 60 8921088 4349952 73728 73728 26624 28672 0x107041e041c107900e7041c1078107041e40c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
