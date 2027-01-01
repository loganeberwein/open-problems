import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p568 : run (boxS T true false) 60 7962624 1572864 294912 524288 8192 16384 0x30e0c390c38301e70c38107041e430e041c1079e0c383041e430e041c1079c30e041c10790c38107041e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p569 : run (boxS T true false) 60 8404992 1179648 147456 131072 8192 16384 0x320c390c830e702409e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p570 : run (boxS T true false) 60 8404992 1441792 147456 131072 8192 16384 0x320c390c830e702409e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
