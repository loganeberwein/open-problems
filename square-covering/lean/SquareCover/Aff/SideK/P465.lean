import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1347 : run (boxS T true true) 60 9068544 4202496 73728 73728 24576 28672 0x1304e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1348 : run (boxS T true true) 60 9068544 4349952 73728 73728 24576 28672 0x13041e041c107907041c1078107041e41e041c107810700e41e40e0c139c107041e030e41c20c390790c381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1349 : run (boxS T true true) 60 8921088 4276224 73728 147456 28672 32768 0x304e04c1390704c1381304e41e04c13813041e41c1304e041c107907904c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
