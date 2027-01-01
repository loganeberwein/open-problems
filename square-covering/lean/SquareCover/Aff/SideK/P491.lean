import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1419 : run (boxS T true true) 60 8773632 4497408 73728 73728 38912 40960 0x107041e041c10790c381304e7041c1078107041e4304e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1420 : run (boxS T true true) 60 8773632 4644864 73728 73728 36864 38912 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1421 : run (boxS T true true) 60 8773632 4644864 73728 73728 38912 40960 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
