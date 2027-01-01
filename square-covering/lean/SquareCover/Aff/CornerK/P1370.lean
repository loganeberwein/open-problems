import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3664 : run (boxR T) 60 327680 1245184 65536 65536 278528 286720 0x108270824e0824209c209390824c383270c8324209e0824209c3820908270e4320c9c320908279 (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3665 : run (boxR T) 60 458752 1114112 65536 65536 278528 282624 0x304209e0c1082790409c2093820908270824e702421c3820930e4320c9e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3666 : run (boxR T) 60 458752 1114112 65536 65536 282624 286720 0x1e0c07901c1078107041e7041c3810270e420c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
