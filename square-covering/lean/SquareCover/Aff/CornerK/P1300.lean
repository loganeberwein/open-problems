import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3485 : run (boxR T) 60 196608 1638400 65536 65536 266240 270336 0x2090270824209e0824209c209082790824209c2093820908270824e70824c3820930e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3486 : run (boxR T) 60 196608 1769472 65536 65536 262144 266240 0xe039021c2090827830824209e70824209c209082782108270824209e420908270824e0824209c39e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
