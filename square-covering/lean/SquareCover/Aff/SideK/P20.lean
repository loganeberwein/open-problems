import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p67 : run (boxS T true false) 60 2949120 524288 589824 524288 32768 40960 0x209320824c90c09380380e7082430e0c39e70c3830e430e093084e0824c39e30c832430e0c39c0c3830e78e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p68 : run (boxS T true false) 60 3833856 262144 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p69 : run (boxS T true false) 60 3686400 655360 147456 131072 32768 40960 0x320c90c832704e0824320c9c13930e0824320c9c138210c82704e409320824c9c0c939 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
