import SquareCover.Aff.Corner
namespace SquareCover.Aff.Corner
set_option maxRecDepth 1000000
theorem p3389 : run (boxR T) 60 327680 1507328 65536 65536 258048 262144 0x20902108278304209e7084209c20908278108270824209e4209082720824209c139e (fun c => Nat.beq c 0) = true := by decide +kernel
theorem p3390 : run (boxR T) 60 458752 1441792 65536 131072 253952 262144 0x90704209e0824320c39c090879024209c200790209082780704209e7820c90c830e7007801e4070421e01c1079e7 (fun c => Nat.beq c 0) = true := by decide +kernel
end SquareCover.Aff.Corner
