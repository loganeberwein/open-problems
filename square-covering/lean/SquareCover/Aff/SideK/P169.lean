import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p498 : run (boxS T true false) 60 5750784 2359296 147456 262144 57344 65536 0x107038241e041c21079041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p499 : run (boxS T true false) 60 5455872 2752512 147456 131072 57344 65536 0x30e0c390c3830e704c1078304e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p500 : run (boxS T true false) 60 5455872 3014656 147456 131072 57344 61440 0x13041e0c1390c3830e7041c1078107041e413041e0c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
