import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4339 : run (boxR T) 60 720896 458752 65536 65536 327680 335872 0x3041e01c1079041c13810270e7024c3820930e430e0c39e01c1027810704209e41070e04c39c20930e084c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4340 : run (boxR T) 60 917504 131072 131072 131072 327680 335872 0x304e0c10790c38327024c38209304e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4341 : run (boxR T) 60 851968 327680 65536 65536 327680 335872 0x20908270c38304e420c9e0380e42039c1304e04c1390279 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
