import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p414 : run (boxS T true false) 60 8404992 2883584 147456 262144 16384 24576 0xc903270e0c81070e432041c39c107903240c9c3832041c390c81070e7041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p415 : run (boxS T true false) 60 8699904 2752512 147456 131072 16384 24576 0x20c39030e70c3830e40e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p416 : run (boxS T true false) 60 8699904 3014656 147456 131072 16384 24576 0x30e0c3903830e70c3830e430e0c39e0c3830e430e0c39c30e041c10790c383041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
