import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p474 : run (boxS T true false) 60 6856704 1703936 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c210380e780c39030e7030e430e0c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p475 : run (boxS T true false) 60 7004160 1703936 73728 131072 0 4096 0x107041e030e40c39c0c39030e79041c10780c39030e7030e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p476 : run (boxS T true false) 60 6930432 1703936 147456 131072 4096 8192 0x30e0c390c3830e70c3830e430e01c10279e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
