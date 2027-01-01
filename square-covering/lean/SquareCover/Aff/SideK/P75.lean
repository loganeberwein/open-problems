import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p219 : run (boxS T true false) 60 4571136 3276800 147456 131072 36864 40960 0x304e0c13908270c83241e0c13830e41c320907904c138130e7041c13810704e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p220 : run (boxS T true false) 60 4497408 3473408 73728 65536 32768 36864 0x10704e041c1390c8270c83241e04c138130e421c3209079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p221 : run (boxS T true false) 60 4497408 3604480 73728 65536 32768 36864 0x1c08780701e700701e01c39e0070039e4107038241e041c209079c00c9c079041c13810704e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
