import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p459 : run (boxS T true false) 60 5455872 2883584 147456 262144 40960 49152 0x30e0c390c3830e70c3830e430e0c39e0c380e40e09c30e0c390c3830e79038241c30e0c39038278107038241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p460 : run (boxS T true false) 60 5750784 2883584 147456 262144 40960 49152 0x21070c380e40e09e041c21079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p461 : run (boxS T true false) 60 6193152 2359296 294912 262144 40960 49152 0x107041e041c10790c138304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
