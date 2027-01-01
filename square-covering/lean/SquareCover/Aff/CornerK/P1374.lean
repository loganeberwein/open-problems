import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3674 : run (boxR T) 60 458752 1507328 65536 65536 282624 286720 0x3021e039009c20907830824209e70824209c209382108270824209e420930e082409c39e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3675 : run (boxR T) 60 65536 1638400 65536 65536 278528 286720 0x209070e0824c390c383270c8324209e04c3830e4320c9c20908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3676 : run (boxR T) 60 65536 1769472 65536 65536 278528 282624 0x8270824209e0209c209082790824209c213820908270e70824c38130e430e0c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
