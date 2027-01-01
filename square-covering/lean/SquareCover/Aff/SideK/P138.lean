import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p411 : run (boxS T true false) 60 8404992 2359296 147456 262144 16384 24576 0xc903270e0c81070e432041c39c10790241c3832041c90c810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p412 : run (boxS T true false) 60 8699904 2228224 147456 131072 16384 24576 0x39027030e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p413 : run (boxS T true false) 60 8699904 2490368 147456 131072 16384 24576 0xc39030e70830e40c39e0c3830e430e0c39c30e0c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
