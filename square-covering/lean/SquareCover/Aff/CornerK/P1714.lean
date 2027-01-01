import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4533 : run (boxR T) 60 1376256 917504 65536 131072 344064 352256 0x209082708421e041c10790824209c21078107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4534 : run (boxR T) 60 1507328 917504 65536 131072 344064 352256 0x30e0c90c383270c8243209e0824209c2108790c3832430e0c9c32090c8278209082708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4535 : run (boxR T) 60 1703936 131072 131072 131072 344064 352256 0x130824e08241c20902790c078107041e70824209c3210827820908270209e4107041e01c20939e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
