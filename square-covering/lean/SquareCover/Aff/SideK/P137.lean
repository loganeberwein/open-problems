import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p408 : run (boxS T true false) 60 7372800 2883584 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c10781070241e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p409 : run (boxS T true false) 60 7962624 2359296 294912 262144 16384 24576 0x30e041c10790c38107041e70c138107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p410 : run (boxS T true false) 60 7962624 2883584 294912 262144 16384 24576 0x13041e041c10790c38107041e7041c1078107041e413041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
