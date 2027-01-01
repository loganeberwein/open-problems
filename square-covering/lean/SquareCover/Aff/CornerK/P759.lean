import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2027 : run (boxR T) 60 131072 1835008 131072 262144 73728 81920 0x209082720824209c90824209c8209082727041e08241c8209082724204c9c2090380e7b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2028 : run (boxR T) 60 327680 1703936 65536 131072 73728 81920 0x824209e0082790209082780824209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
