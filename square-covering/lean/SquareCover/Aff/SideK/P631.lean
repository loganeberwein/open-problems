import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1812 : run (boxS T true true) 60 8994816 5160960 147456 147456 32768 36864 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1813 : run (boxS T true true) 60 8994816 5160960 147456 147456 36864 40960 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1814 : run (boxS T true true) 60 9216000 4866048 73728 147456 32768 36864 0x107041e041c10790430e0c39c10c380701e78101c0780701e7040701e01c079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
