import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p705 : run (boxS T true true) 60 4571136 147456 147456 147456 16384 20480 0x4c13900c39c0830e780c3830e7030e0c39e701304e40830e7020c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p706 : run (boxS T true true) 60 4571136 147456 147456 147456 20480 24576 0x101c0780701e7040701e01c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p707 : run (boxS T true true) 60 4571136 442368 147456 147456 16384 24576 0xc3830e7030e0c39e030e0c39c0c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p708 : run (boxS T true true) 60 4423680 884736 294912 294912 16384 24576 0x107041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p709 : run (boxS T true true) 60 4128768 1769472 589824 589824 16384 24576 0x107041e041c107b02409c10780907041ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p710 : run (boxS T true true) 60 2949120 2949120 589824 589824 16384 24576 0xcb0e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
