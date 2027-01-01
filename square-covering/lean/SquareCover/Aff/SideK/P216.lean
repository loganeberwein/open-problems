import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p625 : run (boxS T true false) 60 5455872 3276800 147456 131072 24576 28672 0x13041e041c10790c3813041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p626 : run (boxS T true false) 60 5455872 3276800 147456 131072 28672 32768 0x30e0c1390c3830e7041c1078107041e4304e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p627 : run (boxS T true false) 60 5455872 3538944 147456 131072 24576 28672 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
