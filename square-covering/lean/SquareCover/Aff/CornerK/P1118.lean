import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2995 : run (boxR T) 60 720896 917504 65536 131072 196608 204800 0x1070242039e042039c2090c380e79041c2090827809027038304e420c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2996 : run (boxR T) 60 917504 655360 131072 131072 196608 204800 0x2090c380701e7038304e430240e0c079e021c0e0079021c10832780824209e79e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2997 : run (boxR T) 60 917504 917504 131072 131072 196608 204800 0x30e0c139082704c1381301e430e0c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
