import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p935 : run (boxS T true false) 60 6709248 3801088 73728 131072 0 4096 0x3041e030e40c39c0c39030e790c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p936 : run (boxS T true false) 60 6635520 3801088 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p937 : run (boxS T true false) 60 6561792 4063232 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p938 : run (boxS T true false) 60 6709248 4063232 73728 131072 0 4096 0x1304e030e40c39c0c39030e790c380c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
