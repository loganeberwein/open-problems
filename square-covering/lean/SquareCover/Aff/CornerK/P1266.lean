import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3384 : run (boxR T) 60 458752 1245184 65536 65536 253952 258048 0x1e0c07901c108278082704209e704209c20908781082708241e4209082704e0824209c1079e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3385 : run (boxR T) 60 458752 1245184 65536 65536 258048 262144 0x30e007901c2090827807084209e70824209c2090278108270824209e4209320824209c9e (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
