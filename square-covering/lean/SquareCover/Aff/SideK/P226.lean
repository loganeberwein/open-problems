import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p648 : run (boxS T true false) 60 5160960 3276800 147456 131072 36864 40960 0x107041e041c10790c1383041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p649 : run (boxS T true false) 60 5160960 3538944 147456 131072 32768 40960 0x41c1078107041e70107041e041c1079e01c078107041e4107041e041c1079c0701e041c1079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p650 : run (boxS T true false) 60 5013504 3932160 294912 262144 32768 40960 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
