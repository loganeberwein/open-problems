import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p1930 : run (boxR T) 60 458752 1507328 65536 65536 69632 73728 0x8421e102039080e7801e70824209c82090827240902720824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1931 : run (boxR T) 60 131072 1835008 131072 262144 65536 73728 0x209082704e0824209c090790824209c8209082727041e0824209c82090827242090720824209c9c2090380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p1932 : run (boxR T) 60 327680 1703936 65536 131072 65536 73728 0x810724204c9c9020908278327 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
