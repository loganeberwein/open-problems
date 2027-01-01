import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p577 : run (boxS T true false) 60 8994816 1179648 147456 131072 8192 16384 0xc39030e70830e420c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p578 : run (boxS T true false) 60 8994816 1441792 147456 131072 8192 16384 0xc39030e703830e40e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p579 : run (boxS T true false) 60 9289728 1179648 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
