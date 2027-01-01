import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p576 : run (boxS T true false) 60 6045696 3538944 147456 131072 20480 24576 0x30e0c10790c3830e704c1078107041e430e04c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p577 : run (boxS T true false) 60 6340608 3276800 147456 131072 16384 24576 0xc3900e70830e40c39e0c38304e430e0c39c30e041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p578 : run (boxS T true false) 60 6340608 3538944 147456 131072 16384 24576 0x20c39030e70c3830e40e0c39e0c38107041e430e04c1079c13041e041c10790c38107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
