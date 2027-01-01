import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2168 : run (boxR T) 60 851968 1703936 65536 131072 81920 90112 0x20c901c07830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2169 : run (boxR T) 60 983040 1638400 65536 65536 81920 90112 0x210870241e01c210827908242039c81087082409e704e010784084209e0079c20902720421c09390241c82090827279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2170 : run (boxR T) 60 983040 1769472 65536 65536 81920 90112 0x421e039041c2090278041e7021027240241c9e00704e010790421c80708409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
