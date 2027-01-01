import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p352 : run (boxS T true false) 60 8404992 1310720 147456 262144 16384 24576 0x1070e0c8324320c9c1079041c38320c90c832704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p353 : run (boxS T true false) 60 8699904 1310720 147456 262144 16384 24576 0x107041e0c3830e420c39c30e0c390c3830e79041c10780c39030e703830e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p354 : run (boxS T true false) 60 8404992 1835008 147456 262144 16384 24576 0x1070e0c8324320c9c1079041c38320c90c8327041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
