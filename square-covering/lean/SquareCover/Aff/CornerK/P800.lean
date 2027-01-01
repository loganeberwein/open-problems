import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2137 : run (boxR T) 60 983040 1769472 65536 65536 81920 90112 0x3084209e01079041c20902780421e70209027240241c9e01087024e0c2108279084209c8107082409e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2138 : run (boxR T) 60 851968 1966080 65536 131072 81920 90112 0x320841c80704e409320421c9c90808409c900932727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2139 : run (boxR T) 60 983040 1900544 65536 65536 81920 90112 0x1e10107827084209c8107024e40907208421c9e00421e007901c2090278041e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
