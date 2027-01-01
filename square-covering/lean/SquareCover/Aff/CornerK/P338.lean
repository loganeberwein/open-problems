import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p932 : run (boxS T true false) 60 6930432 3538944 147456 131072 0 4096 0x30e030e40c39c0c39030e790c380c39030e7030e40c39e70c380c39030e7030e40c39e430e030e40c39c0c39030e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p933 : run (boxS T true false) 60 6930432 3538944 147456 131072 4096 8192 0xc39030e703830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p934 : run (boxS T true false) 60 6561792 3801088 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
