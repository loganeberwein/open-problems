import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p445 : run (boxS T true false) 60 5603328 2359296 294912 262144 32768 40960 0x107041e041c1079041c13810704e7041c1078107041e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p446 : run (boxS T true false) 60 5603328 2883584 294912 262144 32768 40960 0x107041e041c1079041c1078107041e70841c30e03908278209070c3830e42039e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p447 : run (boxS T true false) 60 6193152 2359296 294912 262144 32768 40960 0x13041e04c10790c3830e7041c1078107041e4107041e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
