import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4554 : run (boxR T) 60 458752 1703936 65536 131072 344064 352256 0x2090830e7082420c39e0c3830e430e0c39c20c390c3830e790c3830e4209c30e0c390827830e0908270824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4555 : run (boxR T) 60 327680 1966080 65536 131072 344064 352256 0x107041e0409c10790409c10782090827024209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4556 : run (boxR T) 60 458752 1966080 65536 131072 344064 352256 0x9027041e0c830e4209c0908279024209c09082782090830e70824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
