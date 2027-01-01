import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p157 : run (boxS T true false) 60 4534272 3833856 36864 32768 16384 18432 0x30e0c1390c3830e7041c1078107041e4304e0c139e0c13813041e430e0c1079c107041e041c107904c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p158 : run (boxS T true false) 60 4534272 3899392 36864 32768 16384 18432 0xc078301e700701e01c079e00701e413041e041c1079c01c079041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
