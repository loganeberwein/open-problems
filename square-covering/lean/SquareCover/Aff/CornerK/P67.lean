import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p182 : run (boxS T true false) 60 4423680 2621440 294912 524288 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p183 : run (boxS T true false) 60 589824 2621440 589824 524288 8192 16384 0x130e041c13907041e0c3b041c107830ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
