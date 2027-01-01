import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p439 : run (boxS T true false) 60 9142272 2359296 294912 262144 24576 32768 0x107041e041c107904c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p440 : run (boxS T true false) 60 9142272 2883584 294912 262144 24576 32768 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p441 : run (boxS T true false) 60 5013504 2359296 294912 262144 32768 40960 0x130e04c39070841e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
