import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1847 : run (boxS T true true) 60 8552448 5603328 294912 294912 40960 49152 0x21087041e041c107908421c107810107830e7041e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1848 : run (boxS T true true) 60 8994816 4866048 147456 147456 40960 45056 0x107041e041c1079041c1078102704209e7041c1078107041e4102704209e042039c103830e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1849 : run (boxS T true true) 60 8994816 4866048 147456 147456 45056 49152 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
