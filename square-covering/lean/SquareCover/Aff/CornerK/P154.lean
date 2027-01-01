import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p412 : run (boxS T true false) 60 8994816 655360 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p413 : run (boxS T true false) 60 8994816 917504 147456 131072 8192 16384 0xc39030e70830e420c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p414 : run (boxS T true false) 60 9289728 655360 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
