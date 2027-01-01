import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p4459 : run (boxR T) 60 1638400 917504 65536 131072 335872 344064 0x209082708421e041c10790824209c210878107041e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4460 : run (boxR T) 60 1769472 917504 65536 131072 335872 344064 0x30e090c38270c8243209e08421c2108790c382430e09c3209082782108708421e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4461 : run (boxR T) 60 1966080 655360 131072 131072 335872 344064 0x30e0c1079041c38107041e7041c203908278209082708421e4107082409e082409c21079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
