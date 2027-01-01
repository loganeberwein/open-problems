import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1463 : run (boxS T true true) 60 8404992 4423680 147456 294912 40960 49152 0x201c907 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1464 : run (boxS T true true) 60 8699904 4276224 147456 147456 40960 49152 0x1304e04c1079087041e041c09078107041e404e0c39c0c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1465 : run (boxS T true true) 60 8626176 4571136 73728 147456 40960 45056 0x1072041c904c810727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1466 : run (boxS T true true) 60 8773632 4497408 73728 73728 40960 45056 0x1304e04c1390704c81304e4209e04c1078107041e4039c107041e041c209079038304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
