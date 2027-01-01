import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p190 : run (boxS T true false) 60 4571136 3276800 147456 131072 24576 32768 0x320907041e0841c1390c832704c3813241e041c13810704e43209c320c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p191 : run (boxS T true false) 60 4497408 3473408 73728 65536 24576 28672 0x320907041e0841c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p192 : run (boxS T true false) 60 4497408 3604480 73728 65536 24576 26624 0x107041e041c1079041c138130e7041c13810704e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p193 : run (boxS T true false) 60 4497408 3604480 73728 65536 26624 28672 0x10708241e041c21079041c13810704e70c8241c1078210704e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
