import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1914 : run (boxS T true true) 60 9216000 4866048 73728 147456 61440 65536 0x10c38270430e09e041c1087904c13830e41c1304e01c07907830e0c390701c07830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1915 : run (boxS T true true) 60 9363456 4866048 73728 147456 61440 65536 0x1082704209e041c10790c3830e41c30e0c3907830e09070c380e41e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1916 : run (boxS T true true) 60 9289728 5160960 147456 147456 57344 61440 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
