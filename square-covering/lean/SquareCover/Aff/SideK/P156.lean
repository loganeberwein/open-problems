import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p462 : run (boxS T true false) 60 6193152 2883584 294912 262144 40960 49152 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p463 : run (boxS T true false) 60 6782976 2621440 294912 524288 40960 49152 0x107041e04c10790c13830e7041c1078107041e4107041e041c1079e0c3830e430e0c39c304e0c1390c3830e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
