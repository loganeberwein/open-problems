import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p471 : run (boxS T true false) 60 6561792 1966080 73728 131072 0 4096 0x107041e030e40c39c0c39030e79042039c20390c3830e780c3903830e703830e430e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p472 : run (boxS T true false) 60 6709248 1966080 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p473 : run (boxS T true false) 60 6635520 1966080 147456 131072 4096 8192 0x30e0c390c3830e70c3830e4301e01c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
