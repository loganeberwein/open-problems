import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4515 : run (boxR T) 60 327680 917504 65536 131072 344064 352256 0x20903830e7080e4320c9e082430e0c39c0e0c390c832790c3830e4209c209078320c9082708241e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4516 : run (boxR T) 60 458752 917504 65536 131072 344064 352256 0x10827024209e04209c2090380e79080e430e0c39c30e0c390c3830e780e0c390c3830e70c3830e430e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4517 : run (boxR T) 60 655360 131072 131072 131072 344064 352256 0x30e0c3908270c3830e4209e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
