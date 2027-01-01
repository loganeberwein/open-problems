import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4096 : run (boxR T) 60 327680 655360 65536 131072 311296 319488 0x2090827041e0841c1079084209c10278209082704209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4097 : run (boxR T) 60 458752 589824 65536 65536 311296 319488 0x30e0c390c383270c830e430e0c9e0c3830e4209c30e0c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4098 : run (boxR T) 60 458752 720896 65536 65536 311296 319488 0x30e0c390c3830e70c83243209e0c3830e430e0c39c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4099 : run (boxR T) 60 327680 917504 65536 131072 311296 319488 0x210827041e041c10790824209c1078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
