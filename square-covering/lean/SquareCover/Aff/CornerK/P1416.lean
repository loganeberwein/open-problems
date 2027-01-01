import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3780 : run (boxR T) 60 458752 1376256 65536 65536 286720 294912 0x20908270824209e04c381070e4209c20c9080e79 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3781 : run (boxR T) 60 458752 1507328 65536 65536 286720 290816 0x870824209e0c21082790241c138210708241e70824c138209082704e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3782 : run (boxR T) 60 458752 1507328 65536 65536 290816 294912 0x20902708241e0209c2090827904c381070e70c380930e430e0c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
