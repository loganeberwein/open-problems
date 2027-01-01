import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2645 : run (boxR T) 60 1572864 524288 524288 524288 360448 368640 0x4c0827b082e04c209382c10701e013bb041c0e0908783041ec1070e0c3b808704e082409c2090827b0c8038272ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2646 : run (boxR T) 60 524288 1572864 524288 524288 360448 368640 0x4e0c3b0c382e0c382c30e0bb08c20b830e0c3b0c3803830e703830e430e0c9eee (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
