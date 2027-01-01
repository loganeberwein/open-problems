import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1007 : run (boxS T true true) 60 8515584 4460544 36864 36864 16384 18432 0x10701e041c1079041c1078107041e7041e041c1078107041e41070409e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1008 : run (boxS T true true) 60 8515584 4534272 36864 36864 16384 18432 0x20c107901c8107041e7041e0c10780701e4107041e041c1079c1079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
