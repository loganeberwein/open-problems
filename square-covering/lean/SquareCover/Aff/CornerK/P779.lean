import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2077 : run (boxR T) 60 1507328 65536 65536 65536 81920 90112 0x4e0907080e4c09380e00939070c830e4e40c9e041c0e039304c38304e4e03830e4c30e0c3939079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2078 : run (boxR T) 60 1507328 196608 65536 65536 81920 86016 0x1030e0c39c0c3830e780c3830e7030e0c39e7040c3830e72030e0c39c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
