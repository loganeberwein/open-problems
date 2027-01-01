import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p653 : run (boxS T true false) 60 6266880 2490368 73728 131072 0 4096 0x107041e0c3830e430e0c39c30e0c390c3830e79041c107830e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p654 : run (boxS T true false) 60 6414336 2490368 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e70830e40e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p655 : run (boxS T true false) 60 6340608 2490368 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
