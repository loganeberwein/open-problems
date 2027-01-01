import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p795 : run (boxS T true false) 60 9289728 2752512 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p796 : run (boxS T true false) 60 9289728 3014656 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p797 : run (boxS T true false) 60 5013504 2621440 294912 524288 16384 24576 0x1027024e0824209c209390c83270c83241e041c13b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p798 : run (boxS T true false) 60 5603328 2359296 294912 262144 16384 24576 0x70409e02409c209087904c38209327024c83241e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
