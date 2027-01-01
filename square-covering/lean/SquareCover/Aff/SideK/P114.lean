import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p346 : run (boxS T true false) 60 6193152 1572864 294912 524288 16384 24576 0x107041e030e40c39c0c39030e79041c1380390704e7041c138320c90704e4320c9e0c83241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p347 : run (boxS T true false) 60 6782976 1310720 294912 262144 16384 24576 0x107041e041c107904c13810704e7041c13810704e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p348 : run (boxS T true false) 60 6782976 1835008 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c107810700e409e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
