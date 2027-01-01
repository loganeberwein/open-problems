import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p778 : run (boxS T true false) 60 6782976 2621440 294912 524288 8192 16384 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p779 : run (boxS T true false) 60 7372800 2621440 294912 524288 8192 16384 0x30e0c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
