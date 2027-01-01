import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2854 : run (boxR T) 60 655360 655360 131072 131072 172032 180224 0x30e0c3908270c3830e4209e0c3830e41c30e0c9082790824209c38107270c383241c10780701e40e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2855 : run (boxR T) 60 589824 917504 65536 131072 172032 180224 0x20c07901c3830e70430e1e0c1380e430e039c30e1390c8324c3820930e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2856 : run (boxR T) 60 720896 917504 65536 131072 172032 180224 0x90c3870430e1e0c384c30e13904321c0e0903827830824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
