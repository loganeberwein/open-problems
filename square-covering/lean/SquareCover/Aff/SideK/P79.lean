import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p233 : run (boxS T true false) 60 4276224 3407872 147456 262144 40960 49152 0x701e01c079c01c3830e79041c1381304e4209c30e0c9078130e04c390708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p234 : run (boxS T true false) 60 4497408 3276800 73728 131072 40960 45056 0x320c907041e0841c1390c8327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p235 : run (boxS T true false) 60 4644864 3276800 73728 131072 40960 45056 0x13041e04c10790c3830e704c138130e421e04c138304e4320c9c130e04c39079041c1381304e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
