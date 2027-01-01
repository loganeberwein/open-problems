import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p504 : run (boxS T true false) 60 6193152 2359296 294912 262144 57344 65536 0x107041e041c107904c10783041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p505 : run (boxS T true false) 60 6193152 2883584 294912 262144 57344 65536 0x1070841e041c1079041c1078107041e70c380e4209c30e0c390c380e780e09070c3830e40e09e410708241e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
