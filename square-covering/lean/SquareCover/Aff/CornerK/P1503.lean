import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3998 : run (boxR T) 60 1769472 65536 65536 65536 303104 307200 0x70e01c390c3830e409c320c90827830e0c390827040e0c39e70c3830e4103830e70321e030e0c9c079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3999 : run (boxR T) 60 1736704 65536 32768 65536 307200 311296 0x107041e01c0790c832430e039c10c3830e781038270430e0c9e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p4000 : run (boxR T) 60 1802240 65536 32768 65536 307200 311296 0x10c3830e7041e04320c9c07908241c0e03902782039070c3830e4209e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
