import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2085 : run (boxR T) 60 131072 1835008 131072 262144 73728 81920 0x2090c807272041c81072404c9c107b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2086 : run (boxR T) 60 327680 1703936 65536 131072 73728 81920 0x41e00790209082780824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2087 : run (boxR T) 60 458752 1638400 65536 65536 73728 81920 0x20908270e01c10790824209c8210827041e720090278021e402409e02108279c204c939 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2088 : run (boxR T) 60 458752 1769472 65536 65536 73728 81920 0xe010790421c38041e7024e084041e1c32041c908107279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
