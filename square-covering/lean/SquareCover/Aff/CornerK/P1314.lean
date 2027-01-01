import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3525 : run (boxR T) 60 327680 917504 65536 131072 270336 278528 0x2103270241e04320c9c21082790824c1078210704e7 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3526 : run (boxR T) 60 458752 851968 65536 65536 270336 278528 0x20902708241e08324209c209079 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3527 : run (boxR T) 60 458752 983040 65536 65536 270336 278528 0x1070e009c07904c38130e7082430e0c39e08241c07820907041e4304e0c39c320c390c3830e79 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
