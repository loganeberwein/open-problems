import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p155 : run (boxS T true false) 60 4460544 3833856 36864 32768 17408 18432 0x107041e041c1079041c1078107041e7041c1078107041e4107041e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p156 : run (boxS T true false) 60 4460544 3899392 36864 32768 16384 18432 0x1c0780701e700701e01c079e00701e4107041e041c1079c01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
