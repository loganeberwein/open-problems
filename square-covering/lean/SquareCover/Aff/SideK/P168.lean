import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p495 : run (boxS T true false) 60 5087232 3014656 73728 131072 61440 65536 0xc3830e7030e0c39e00e40e09c0c390c3830e79038241c30e0c390380e781070382421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p496 : run (boxS T true false) 60 5234688 3014656 73728 131072 61440 65536 0x700e09e041c09079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p497 : run (boxS T true false) 60 5455872 2359296 147456 262144 57344 65536 0x30e0c390380e70c3830e430e0c9e0c380e4209c30e0c390c82790841c13810704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
