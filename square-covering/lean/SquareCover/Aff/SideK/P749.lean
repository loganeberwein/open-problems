import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2163 : run (boxR T) 60 983040 1507328 65536 65536 86016 90112 0x7209032720824041e09c01c9079013241c8320390c8301e70e7040c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2164 : run (boxR T) 60 589824 1638400 65536 65536 81920 90112 0x7084209c107802409e4209082704e08421c090279e01c084209e102090827808421e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2165 : run (boxR T) 60 589824 1769472 65536 65536 81920 90112 0x107808421e407041e0090279e010087879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2166 : run (boxR T) 60 720896 1703936 65536 131072 81920 90112 0x101c07830e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2167 : run (boxR T) 60 655360 1966080 131072 131072 81920 90112 0x9070400784041e1e1e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
