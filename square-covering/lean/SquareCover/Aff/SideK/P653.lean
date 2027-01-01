import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1880 : run (boxS T true true) 60 8994816 4866048 147456 147456 49152 53248 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1881 : run (boxS T true true) 60 8994816 4866048 147456 147456 53248 57344 0x107041e041c1079041c1078107041e7041c1078107041e41070421e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1882 : run (boxS T true true) 60 8994816 5160960 147456 147456 49152 53248 0x701e0c39041c1078107041e701c07830e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
