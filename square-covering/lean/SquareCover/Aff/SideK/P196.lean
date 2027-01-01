import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p568 : run (boxS T true false) 60 5529600 3801088 73728 131072 16384 20480 0x701e0830e40c39c30e0c390c3830e79041c10780c3900e703830e40c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p569 : run (boxS T true false) 60 5455872 3801088 147456 131072 20480 24576 0x1c079041c1078107041e7007009e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p570 : run (boxS T true false) 60 5455872 4063232 147456 131072 16384 24576 0x0 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p571 : run (boxS T true false) 60 5750784 3801088 147456 131072 16384 20480 0x701e041c1079041c1078107041e701c07810700e409e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
