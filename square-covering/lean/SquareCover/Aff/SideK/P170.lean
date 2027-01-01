import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p501 : run (boxS T true false) 60 5455872 3014656 147456 131072 61440 65536 0x701e041c107904c1078304e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p502 : run (boxS T true false) 60 5750784 2752512 147456 131072 57344 65536 0x30e0c39038270c3830e430e0c39e0380e421c30e0c390c380e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p503 : run (boxS T true false) 60 5750784 3014656 147456 131072 57344 65536 0x30e0c390c3830e70c078304e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
