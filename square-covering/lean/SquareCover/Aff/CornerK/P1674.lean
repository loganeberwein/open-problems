import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4431 : run (boxR T) 60 655360 131072 131072 131072 335872 344064 0x30e0c3908270c38304e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4432 : run (boxR T) 60 589824 327680 65536 65536 335872 344064 0x30e0c39070824209e0c3830e4209c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4433 : run (boxR T) 60 589824 458752 65536 65536 335872 344064 0x1304e04c1390c3830e70c3830e40e039e0c13830e430e0c39c30e0c3908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4434 : run (boxR T) 60 720896 327680 65536 65536 335872 344064 0x320c90700e41e0c80e41c30e0c39079 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
