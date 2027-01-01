import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p591 : run (boxS T true false) 60 8404992 3407872 147456 262144 16384 24576 0x320c908327041e041c81070e4132041c39c1079083240c9c107832041c390c81070e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p592 : run (boxS T true false) 60 8699904 3276800 147456 131072 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c38107041e430e0c1079c30e041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
