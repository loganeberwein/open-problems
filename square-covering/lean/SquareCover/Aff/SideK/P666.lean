import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1917 : run (boxS T true true) 60 9289728 5160960 147456 147456 61440 65536 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1918 : run (boxS T true true) 60 8994816 5455872 147456 147456 57344 65536 0x30e0c39041c1078107041e701c0783041e4107041e041c1079e0c382407041e01c079c30e09041c10780701e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1919 : run (boxS T true true) 60 8994816 5750784 147456 147456 57344 65536 0x1070421e041c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
