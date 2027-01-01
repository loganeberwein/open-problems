import SquareCover.Aff.Side
namespace SquareCover.Aff.Side
set_option maxRecDepth 1000000
theorem p2108 : run (boxR T) 60 983040 1703936 65536 131072 73728 81920 0x384041e09e041c9007084209e010790421c20902780421e781327 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2109 : run (boxR T) 60 917504 1966080 131072 131072 73728 81920 0x320908327082401e09c0c9078087082420079e404e0079041c8041e70e0840e09c10720904c8107279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2110 : run (boxR T) 60 1179648 1179648 131072 131072 73728 81920 0x30e024c841c21390c81070e7041c38210702409e43204c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Side
