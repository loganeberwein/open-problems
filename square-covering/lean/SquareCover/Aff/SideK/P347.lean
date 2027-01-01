import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p999 : run (boxS T true true) 60 8478720 4202496 73728 73728 16384 20480 0x132041c9072084c81304e4209c139 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1000 : run (boxS T true true) 60 8441856 4349952 36864 73728 16384 18432 0x41c90c81327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1001 : run (boxS T true true) 60 8515584 4313088 36864 36864 16384 18432 0x10704e041c1079087041e041c2090278107041e4304e04c139c32041c9079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1002 : run (boxS T true true) 60 8515584 4386816 36864 36864 16384 18432 0x107041e041c1079041c1078107041e7041e041c090278107041e41070824209e041c1079c0c90107279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
