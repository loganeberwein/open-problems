import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p562 : run (boxS T true false) 60 6193152 1572864 294912 524288 8192 16384 0x20908270824209e0c3830e430e0c39c30e0c390c8790824c8320c930e708324c830e40c9e03241c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p563 : run (boxS T true false) 60 6782976 1310720 294912 262144 8192 16384 0x90827024209e0830e430e0c39c30e0c390c3832790824c3830e0c3930e70824c38320c930e40c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
