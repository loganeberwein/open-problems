import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1544 : run (boxS T true true) 60 6782976 294912 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1545 : run (boxS T true true) 60 6782976 884736 294912 294912 16384 24576 0x10701e041c1079041c1078107041e70c38070e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1546 : run (boxS T true true) 60 6488064 1769472 589824 589824 16384 24576 0x9083270409e0c830e430e01c39c20c90c3830e7b041c107809083270409ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
