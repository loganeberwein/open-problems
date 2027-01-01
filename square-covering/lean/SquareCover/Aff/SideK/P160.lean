import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p474 : run (boxS T true false) 60 5160960 3014656 147456 131072 53248 57344 0x107041e041c1079041c10783041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p475 : run (boxS T true false) 60 5603328 2359296 294912 262144 49152 57344 0x107041e041c1079041c1078107041e7038241c30e0c390878107038241e410704e04c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p476 : run (boxS T true false) 60 5455872 2752512 147456 131072 49152 57344 0x30e0c390c3830e70c3830e430e0c39e0c3830e40e09c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
