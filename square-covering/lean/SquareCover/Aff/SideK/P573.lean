import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1654 : run (boxS T true true) 60 9289728 5750784 147456 147456 20480 24576 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1655 : run (boxS T true true) 60 8404992 6193152 147456 294912 16384 24576 0x10720c8107241072041c9c1079041c81072041c9041c810727041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1656 : run (boxS T true true) 60 8699904 6045696 147456 147456 16384 20480 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
