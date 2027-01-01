import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4648 : run (boxR T) 60 589824 1441792 65536 131072 352256 360448 0x30e01c0790c38270c3830e430e09e0c3824209c2090827908241c21078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4649 : run (boxR T) 60 720896 1441792 65536 131072 352256 360448 0x30e01c3904c38270c38301e430e09e0c3824209c30e090827908241c209078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4650 : run (boxR T) 60 917504 1179648 131072 131072 352256 360448 0x1304e04c390c3830e704c13830e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
