import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p792 : run (boxS T true false) 60 9289728 2490368 147456 131072 8192 16384 0xc39030e7030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p793 : run (boxS T true false) 60 8994816 2752512 147456 131072 8192 16384 0xe0c390830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p794 : run (boxS T true false) 60 8994816 3014656 147456 131072 8192 16384 0xe0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
