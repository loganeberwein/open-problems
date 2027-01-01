import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p335 : run (boxS T true false) 60 7888896 655360 73728 131072 0 4096 0x30e030e40c39c0c39030e79009c090380e780c39030e703830e430e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p336 : run (boxS T true false) 60 7815168 655360 147456 131072 4096 8192 0x30e0c390c383009e70c38301e430e041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p337 : run (boxS T true false) 60 7815168 917504 147456 131072 0 4096 0x30e030e40c39c0c39030e790c380c39030e7030e40c39e70c380c39030e7030e40c39e430e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
