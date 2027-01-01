import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2114 : run (boxR T) 60 655360 1179648 131072 131072 81920 90112 0x301e0c1390107870824c380e1080e708324209e41072041c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2115 : run (boxR T) 60 589824 1376256 65536 65536 81920 86016 0x30e0c39007870c38080e41e4209c024c938021e1013870c82409c820901c3827041e43208241c9e41320804e409c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2116 : run (boxR T) 60 589824 1376256 65536 65536 86016 90112 0x4e021079080e70c8090724e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
