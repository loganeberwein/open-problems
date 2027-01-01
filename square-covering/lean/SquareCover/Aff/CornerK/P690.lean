import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1844 : run (boxS T true true) 60 9289728 5013504 147456 294912 57344 65536 0x107041e041c10790430e0c39c10c3830e7810c38070e7040701e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1845 : run (boxS T true true) 60 9142272 5603328 294912 294912 57344 65536 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1846 : run (boxS T true true) 60 8847360 6488064 589824 589824 57344 65536 0x107041e0840701e0c39c2101c07830e7b041c81070ee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
