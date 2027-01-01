import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p397 : run (boxS T true false) 60 5750784 2752512 147456 131072 16384 24576 0x30e0c390c3830e70c3830e430e0c39e0c1078107041e430e041c1079c107041e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p398 : run (boxS T true false) 60 5750784 3014656 147456 131072 16384 24576 0x30e0c390c3830e70c3813041e430e0c139e041c1078107041e4107041e041c1079c107041e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
