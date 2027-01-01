import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p1074 : run (boxS T true true) 60 8736768 4460544 36864 36864 17408 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1075 : run (boxS T true true) 60 8736768 4534272 36864 36864 16384 18432 0x901c0780701e70240701e01c1079e0c3830e4107041e041c1079c30e0c39041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
