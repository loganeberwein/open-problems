import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p123 : run (boxS T true false) 60 4276224 3407872 147456 262144 16384 24576 0x210704e041c1390c83270c83241e041c1381304e421c2107904c38130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p124 : run (boxS T true false) 60 4571136 3276800 147456 131072 16384 24576 0x10704e04c1390870c8241e04c38130e41c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p125 : run (boxS T true false) 60 4497408 3538944 73728 131072 16384 20480 0x10704e083241c1390c832704c83241e0841c13810704e43209c320c907904c138130e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
