import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p430 : run (boxS T true false) 60 5750784 2883584 147456 262144 24576 32768 0x1070241e030e4039c0e0c3903830e79041c10780907030e4039e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p431 : run (boxS T true false) 60 6193152 2359296 294912 262144 24576 32768 0x107041e041c107904c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p432 : run (boxS T true false) 60 6193152 2883584 294912 262144 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
