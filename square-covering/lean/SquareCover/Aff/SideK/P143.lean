import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p427 : run (boxS T true false) 60 5603328 2359296 294912 262144 24576 32768 0x107041e041c039079041c13810704e7041c107820c907041e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p428 : run (boxS T true false) 60 5455872 2752512 147456 131072 24576 32768 0x1070830e409e0c3830e40e0c39c30e0c390c83279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p429 : run (boxS T true false) 60 5455872 3014656 147456 131072 24576 32768 0xe0c3900e70c3830e430e0c39e0c3830e430e0c39c304e04c10790c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
