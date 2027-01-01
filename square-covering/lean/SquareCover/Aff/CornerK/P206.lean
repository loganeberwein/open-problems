import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p551 : run (boxS T true false) 60 8994816 1703936 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p552 : run (boxS T true false) 60 8921088 1966080 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p553 : run (boxS T true false) 60 9068544 1966080 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p554 : run (boxS T true false) 60 8994816 1966080 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
