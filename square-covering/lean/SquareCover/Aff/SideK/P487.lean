import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1409 : run (boxS T true true) 60 8699904 4276224 147456 147456 32768 36864 0x907030e41e0c381304e41c30e04c13907904c1381304e70c832409c38130e04c13908704e4107204c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1410 : run (boxS T true true) 60 8699904 4276224 147456 147456 36864 40960 0x107041e041c10790c38304e704c80c9072404c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
