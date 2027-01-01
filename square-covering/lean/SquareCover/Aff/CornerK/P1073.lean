import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2873 : run (boxR T) 60 262144 1310720 262144 262144 172032 180224 0x209082701e0832421304209e04209c0279c0901c38027009e7b01c2108278090c380701e7082430e01c079ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2874 : run (boxR T) 60 262144 1835008 262144 262144 172032 180224 0x1304209e021c2090827b08241c078130ee (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2875 : run (boxR T) 60 589824 1179648 65536 131072 172032 180224 0xc82701e01c3903830e41c30e0c9027830e0c90801e708242009c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
