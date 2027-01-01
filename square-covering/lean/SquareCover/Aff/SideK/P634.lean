import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1819 : run (boxS T true true) 60 8994816 5603328 147456 294912 32768 40960 0x107041e041c10790430e01c079c10c380701e780e0c39041c1078107041e70c38301e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1820 : run (boxS T true true) 60 9289728 5603328 147456 294912 32768 40960 0x107041e041c10790430e01c079c10c380701e7820c3901c078107041e70830e4107041e041c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
