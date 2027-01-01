import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p40 : run (boxS T true false) 60 3686400 262144 147456 262144 16384 24576 0x1030824e7021c07830e40824c39e04c8132430824e00e0c39c210c383279c30e0c390824c382132793 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p41 : run (boxS T true false) 60 3981312 131072 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p42 : run (boxS T true false) 60 3907584 393216 73728 131072 16384 20480 0x1c38070e70c8324320c9e0070e039c320c90c8327904c81324c38130e0c39070e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
