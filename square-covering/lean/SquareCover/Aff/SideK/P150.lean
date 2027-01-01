import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p448 : run (boxS T true false) 60 6193152 2883584 294912 262144 32768 40960 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p449 : run (boxS T true false) 60 6782976 2621440 294912 524288 32768 40960 0x13041e04c10790c3830e7041c1078107041e413041e04c1079e0c3830e430e0c39c30e0c390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
