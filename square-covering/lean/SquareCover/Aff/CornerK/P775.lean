import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2068 : run (boxR T) 60 655360 393216 131072 131072 81920 90112 0x20908272084209c209082790421c3820907024e7007840e0079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2069 : run (boxR T) 60 917504 262144 131072 262144 81920 90112 0x901c0780701e7007840704209e01c079e004e40701e01c079c0c80e41e04c1079021c108327807040e039e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2070 : run (boxR T) 60 589824 655360 65536 131072 81920 90112 0x82701e0240c9c079080c39303830e4e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
