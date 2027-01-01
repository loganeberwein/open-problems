import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3023 : run (boxR T) 60 131072 917504 131072 131072 204800 212992 0x1070e0c39041304e0c39c0c3832780c383270e70c039380824e43209e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3024 : run (boxR T) 60 327680 655360 65536 131072 204800 212992 0x2039082703824209e0c82421c09079082409c2108782108704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3025 : run (boxR T) 60 458752 655360 65536 131072 204800 212992 0x907082409e0824209c20c39080e79041c0907809070824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
