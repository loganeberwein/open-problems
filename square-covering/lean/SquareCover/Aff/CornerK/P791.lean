import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2108 : run (boxR T) 60 393216 1441792 131072 131072 81920 90112 0x720209027241c90c380c39070324e70027801e420139c320c90780107801e70824320c9e421070e08084e4209c04c939e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2109 : run (boxR T) 60 131072 1835008 131072 262144 81920 90112 0x209082720824209c908241c82090827270421e01324209c2090c078301e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2110 : run (boxR T) 60 327680 1703936 65536 131072 81920 90112 0x824209e0209082790209082780824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
