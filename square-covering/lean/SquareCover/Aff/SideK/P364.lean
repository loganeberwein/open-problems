import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1048 : run (boxS T true true) 60 8663040 4386816 36864 36864 22528 24576 0x107041e041c107900e7041c1078107041e40c39e041c1078107041e4304e04c139c107041e041c107904c1381304e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1049 : run (boxS T true true) 60 8773632 4202496 73728 73728 20480 24576 0x107041e041c039079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1050 : run (boxS T true true) 60 8736768 4313088 36864 36864 20480 22528 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1051 : run (boxS T true true) 60 8736768 4386816 36864 36864 20480 21504 0x107041e041c107904c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
