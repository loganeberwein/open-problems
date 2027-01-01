import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2091 : run (boxR T) 60 1638400 65536 65536 65536 81920 90112 0x107041e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2092 : run (boxR T) 60 1638400 196608 65536 65536 81920 86016 0x1082430e0c39c0c3830e780827030e039e7040c3830e7030e0c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2093 : run (boxR T) 60 1638400 196608 65536 65536 86016 90112 0x10c3830e40e039c0c3830e782090380e7030e0c39e7040c3830e7030e0c39e030e0c39c0c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
