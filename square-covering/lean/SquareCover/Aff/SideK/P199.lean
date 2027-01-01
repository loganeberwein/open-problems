import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p579 : run (boxS T true false) 60 6045696 3801088 147456 131072 16384 20480 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p580 : run (boxS T true false) 60 6045696 3801088 147456 131072 20480 24576 0x1c0790c138107041e700701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p581 : run (boxS T true false) 60 6045696 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p582 : run (boxS T true false) 60 6340608 3932160 147456 262144 16384 24576 0x30e430e0c39c01c0790c38304e780701e041c10790c1078107041e701c078107041e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
