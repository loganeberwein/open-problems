import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p154 : run (boxS T true false) 60 4423680 1572864 294912 524288 0 8192 0x30e041c10790c38107041e70c38107041e430e041c1079e0c38107041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p155 : run (boxS T true false) 60 1179648 1572864 1179648 524288 8192 16384 0x30e0c390c83270c8324e041c107b0c38107041ee0c38107041ec30e041c107ba (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
