import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2111 : run (boxR T) 60 458752 1703936 65536 131072 81920 90112 0x132041c932082409c8210827041e40902720824209c139c90c80902720824209c9024c820908272727 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2112 : run (boxR T) 60 327680 1966080 65536 131072 81920 90112 0x10209082780209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2113 : run (boxR T) 60 458752 1966080 65536 131072 81920 90112 0x1072039041c810727203801e40e01079c2090279041c8107241072041c9c80870e01079084209c3807041e727 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
