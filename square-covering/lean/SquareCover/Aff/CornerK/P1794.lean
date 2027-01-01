import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4750 : run (boxR T) 60 589824 1966080 65536 131072 360448 368640 0x20c90704e0c830e41c10790c3810701e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4751 : run (boxR T) 60 720896 1966080 65536 131072 360448 368640 0x1e104c3830e704c3810704e4320c9e0404e039c0704e01390c3830e790c830e41c13830e0c390c832703241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4752 : run (boxR T) 60 851968 1703936 65536 131072 360448 368640 0x20c9027041e0c3830e420c39c2090279041c10782090827024209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
