import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2127 : run (boxR T) 60 983040 1507328 65536 65536 81920 86016 0x87082407201079e021082790824301e09c10720c90107278007824041e039e703209027240107241c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2128 : run (boxR T) 60 983040 1507328 65536 65536 86016 90112 0x10720c9013272007824041e039c01c9079013241c807201390830e70e70404c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2129 : run (boxR T) 60 589824 1638400 65536 65536 81920 86016 0x107021080e78401c80e41072039e00e103879e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
