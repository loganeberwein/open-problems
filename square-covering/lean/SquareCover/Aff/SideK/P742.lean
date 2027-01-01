import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2143 : run (boxR T) 60 1671168 851968 32768 65536 86016 90112 0x10c38270430e039e01c08790c138130830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2144 : run (boxR T) 60 1638400 983040 65536 65536 81920 90112 0x10c38270430e039e01c0879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2145 : run (boxR T) 60 1769472 917504 65536 131072 81920 90112 0x1038270430e09e01c0790c1380701e420c39c1070409e01c0790c38304e7830e090c13830e70c38241304e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2146 : run (boxR T) 60 1966080 655360 131072 131072 81920 90112 0x20c39070c38304e41e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
