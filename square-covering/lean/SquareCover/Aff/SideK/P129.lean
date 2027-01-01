import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p390 : run (boxS T true false) 60 5160960 3014656 147456 131072 16384 20480 0x107041e030e4039c0e0c390830e79041c10781070241e70241c20907830e0c390870841e4130e04c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p391 : run (boxS T true false) 60 5160960 3014656 147456 131072 20480 24576 0x107041e041c1079041c1078107041e7041c1078107041e4130e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p392 : run (boxS T true false) 60 5455872 2359296 147456 262144 16384 24576 0x320c907041e04c813241c107904c81327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
