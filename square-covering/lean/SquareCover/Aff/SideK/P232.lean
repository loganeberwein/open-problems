import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p664 : run (boxS T true false) 60 5160960 3276800 147456 131072 40960 45056 0x107041e041c10790c138304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p665 : run (boxS T true false) 60 5160960 3276800 147456 131072 45056 49152 0x107041e041c10790c1078304e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p666 : run (boxS T true false) 60 5160960 3538944 147456 131072 40960 49152 0x701e01c079c01c0780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p667 : run (boxS T true false) 60 5013504 3932160 294912 262144 40960 49152 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
