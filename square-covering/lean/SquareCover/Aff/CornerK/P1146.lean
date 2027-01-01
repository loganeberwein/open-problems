import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3064 : run (boxR T) 60 393216 655360 131072 131072 212992 221184 0x210827041e0421c1079041c38107041e7041c090782090270824209e413041e041c09079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3065 : run (boxR T) 60 327680 917504 65536 131072 212992 221184 0x20908270824209e08243209c209082790241c203908278203908270c383009e40e0c139e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3066 : run (boxR T) 60 458752 917504 65536 131072 212992 221184 0x107041e0409c09080e79041c209082781070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
