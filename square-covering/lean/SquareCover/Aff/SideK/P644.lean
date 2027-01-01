import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1850 : run (boxS T true true) 60 8994816 5160960 147456 147456 40960 45056 0x701e041c1079041c1078107041e701c078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1851 : run (boxS T true true) 60 8994816 5160960 147456 147456 45056 49152 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1852 : run (boxS T true true) 60 9289728 4866048 147456 147456 40960 45056 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
