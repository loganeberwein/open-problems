import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4303 : run (boxR T) 60 720896 1966080 65536 131072 319488 327680 0x209082703824209e08241c2090879041c21078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4304 : run (boxR T) 60 917504 1703936 131072 131072 319488 327680 0x30e0c3908270c3830e430e039e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4305 : run (boxR T) 60 917504 1966080 131072 131072 319488 327680 0xe0908270c3824209e082421c1079084c1381304e708241c209087810708241e4107041e04c139e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
