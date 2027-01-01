import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p807 : run (boxS T true false) 60 9142272 2883584 294912 262144 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p808 : run (boxS T true false) 60 5013504 2621440 294912 524288 24576 32768 0x704209e01c1087904c38130e70824c3830e41e041c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p809 : run (boxS T true false) 60 5603328 2621440 294912 524288 24576 32768 0x30e0c390c3830e70c38304e430e0c1079e0c3830e430e0c39c30e04c3907b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
