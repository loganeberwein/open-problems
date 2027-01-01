import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2130 : run (boxR T) 60 589824 1638400 65536 65536 86016 90112 0x107010784041e01079c209082780c824320c9e4070e01079084209c38041e7024e008784084209e1c320c90c83279e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2131 : run (boxR T) 60 589824 1769472 65536 65536 81920 90112 0x702090827808421e4070824209e02090c8279e0c10087879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2132 : run (boxR T) 60 720896 1703936 65536 131072 81920 90112 0x301e09041c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2133 : run (boxR T) 60 655360 1966080 131072 131072 81920 90112 0x1070400784084209e1e1e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
