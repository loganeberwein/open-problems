import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p788 : run (boxS T true true) 60 294912 6782976 294912 294912 16384 24576 0x30e041c10790c38107041e708107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p789 : run (boxS T true true) 60 884736 6193152 294912 294912 16384 24576 0x107041e041c1079041c1078107041e7041c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p790 : run (boxS T true true) 60 884736 6782976 294912 294912 16384 24576 0x30e041c10790c38107041e70c38107041e430e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
