import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1815 : run (boxS T true true) 60 9363456 4866048 73728 147456 32768 36864 0x107041e041c10790430e0c39c10c3830e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1816 : run (boxS T true true) 60 9289728 4866048 147456 147456 36864 40960 0x107041e041c1079041c1027810830e7040e0c39e7041c1078107041e410827042039e0430e0c39c10c3830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
