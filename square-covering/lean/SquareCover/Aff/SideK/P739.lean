import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2134 : run (boxR T) 60 1474560 851968 32768 65536 86016 90112 0x720c84102720090279c079024c809027201c0908279024c8300e409e70240c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2135 : run (boxR T) 60 1540096 819200 32768 32768 86016 90112 0x30e0c13907024c8130107240c9e42039e04c138301e409c13041e01c07903830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2136 : run (boxR T) 60 1540096 884736 32768 32768 86016 90112 0x2101c0387830e70c80e410327201c103279e040e09c10c38279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
