import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1831 : run (boxS T true true) 60 9142272 5013504 294912 294912 49152 57344 0x107041e041c10790430e0c39c10c382781087041e7041c1078107041e410c38270430e09e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1832 : run (boxS T true true) 60 9142272 5603328 294912 294912 49152 57344 0x701e01c079041c1078107041e701c0780701e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1833 : run (boxS T true true) 60 8847360 6488064 589824 589824 49152 57344 0x107041e0430e09c10c3827b041c38090c8072701ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
