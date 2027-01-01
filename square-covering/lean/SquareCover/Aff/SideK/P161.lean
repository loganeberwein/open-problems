import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p477 : run (boxS T true false) 60 5455872 3014656 147456 131072 49152 57344 0x30e0c390c3830e704c1078304e430e0c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p478 : run (boxS T true false) 60 5750784 2883584 147456 262144 49152 57344 0x30e0c390c380e70c3830e430e0c39e0c380e421c30e0c390c380e790841c30e03908278107038241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
