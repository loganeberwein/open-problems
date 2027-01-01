import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p479 : run (boxS T true false) 60 6193152 2359296 294912 262144 49152 57344 0x107041e041c10790c138304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p480 : run (boxS T true false) 60 6193152 2883584 294912 262144 49152 57344 0x107041e041c1079041c1078107041e7041c0e03908781070841e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
