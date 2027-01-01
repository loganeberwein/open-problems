import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3513 : run (boxR T) 60 851968 1769472 65536 65536 262144 270336 0x210382702420c9e041c10879 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3514 : run (boxR T) 60 983040 1703936 65536 131072 262144 270336 0x3210c07830e704107021e0c9e030e1c0790c3830e41c1070841e04c10790c2138304e7830e0c39070c07830e4304e0c39e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3515 : run (boxR T) 60 917504 1966080 131072 131072 262144 270336 0x10708421e0c1079041c210783041e70824209c107810708421e42090870409e041c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
