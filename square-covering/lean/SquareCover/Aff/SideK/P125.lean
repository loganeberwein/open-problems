import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p378 : run (boxS T true false) 60 5308416 1572864 589824 524288 49152 57344 0x130e04c3908270c83241e041c07b04c1380701ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p379 : run (boxS T true false) 60 6193152 1572864 294912 524288 49152 57344 0x30e0c390c3830e70c1078304e430e0c39e0c3830e41c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p380 : run (boxS T true false) 60 6782976 1572864 294912 524288 49152 57344 0x30e0c3903830e70c3830e430e0c39e082408270301e039e01c0380e79c301e0c0790824c8209327b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
