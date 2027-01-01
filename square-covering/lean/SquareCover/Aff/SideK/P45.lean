import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p137 : run (boxS T true false) 60 4386816 3899392 36864 32768 16384 18432 0x1c0780701e700701e01c079e00701e4107041e041c1079c01c0279041c1078107041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p138 : run (boxS T true false) 60 4313088 3866624 36864 65536 18432 20480 0xc3830e41c1078130e04c907041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p139 : run (boxS T true false) 60 4386816 3833856 36864 32768 18432 19456 0x107041e041c1079041c13810704e7041c107810704e41320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
