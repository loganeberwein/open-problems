import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4606 : run (boxR T) 60 327680 917504 65536 131072 352256 360448 0x1082708242039e08242039c2090c3830e7903830e430e0c9c320c907830e0c390c83270c8241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4607 : run (boxR T) 60 458752 917504 65536 131072 352256 360448 0x10704209e0409c10827908242039c2090c3830e7820903830e703830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4608 : run (boxR T) 60 655360 131072 131072 131072 352256 360448 0x20908270824209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
