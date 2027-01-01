import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2134 : run (boxR T) 60 851968 1703936 65536 131072 81920 90112 0x209041c10780701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2135 : run (boxR T) 60 983040 1638400 65536 65536 81920 86016 0x421e102103827801e7082409c821087024e4090720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2136 : run (boxR T) 60 983040 1638400 65536 65536 86016 90112 0x2108270241e01c209082790824320079c8210827082409e7041e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
