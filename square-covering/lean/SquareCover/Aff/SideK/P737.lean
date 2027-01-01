import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2129 : run (boxR T) 60 1507328 720896 65536 65536 81920 90112 0x302409e0c390708210704e4041c9e04c13813080e4e41c09304c83041e4e0c3830e4c30e04c139079080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2130 : run (boxR T) 60 1376256 917504 65536 131072 81920 90112 0x2024209c901c38072021c07902401c9c8209021c027807021e703240409c9e701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
