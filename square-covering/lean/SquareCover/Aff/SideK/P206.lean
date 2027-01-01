import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p599 : run (boxS T true false) 60 8994816 3538944 147456 131072 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c38304e430e0c39c30e041c10790c3813041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p600 : run (boxS T true false) 60 9289728 3276800 147456 131072 16384 24576 0xc3900e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p601 : run (boxS T true false) 60 9289728 3538944 147456 131072 16384 24576 0xc39030e703830e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
