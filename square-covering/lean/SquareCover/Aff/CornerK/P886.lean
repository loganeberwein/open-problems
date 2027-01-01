import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p2371 : run (boxR T) 60 655360 786432 131072 262144 114688 122880 0x70e0c9024c1381304e708241304e01c1079e04c2090827b (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p2372 : run (boxR T) 60 917504 786432 131072 262144 114688 122880 0x210830e708430e0c9e021c1082790241c138210708241e7021c078102701e400e4c20939e041c8107041e43204c9c13b (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
