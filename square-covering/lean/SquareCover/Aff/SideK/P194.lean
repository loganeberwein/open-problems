import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p563 : run (boxS T true false) 60 5750784 3276800 147456 131072 16384 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p564 : run (boxS T true false) 60 5750784 3276800 147456 131072 20480 24576 0x304e041c10790c38304e7041c1078107041e4304e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p565 : run (boxS T true false) 60 5750784 3538944 147456 131072 16384 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
